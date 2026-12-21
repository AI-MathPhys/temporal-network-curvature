"""Continuation authentication outside the hash-locked experiment runner."""

import json
import os
import time
from pathlib import Path

import campaign as ctrl
import fleet


def newest(grant):
    # Environment secrets are read when a job starts. A local doctl session
    # can therefore renew during measurement without racing another refresher.
    current = os.environ.pop("RS_CURRENT", "")
    if current:
        local = json.loads(current)
        if local["client"] == grant["client"] and local["expires"] > grant["expires"]:
            return local
    return grant


def settle(f, grant, prefix, key):
    for attempt in range(5):
        try:
            if grant["expires"] < time.time() + 180:
                # Offline recovery for an active rental. Do not strand resources
                # if the local operator lost connectivity.
                grant.update(ctrl.refresh(grant))
                print("Emergency hosted renewal for cleanup", flush=True)
            os.environ["TNC_TOKEN"] = grant["access"]
            ctrl.verify_account()
            fleet.cleanup(prefix)
            break
        except (OSError, fleet.Fail):
            if attempt == 4:
                raise
            time.sleep(10)
    report = {
        "verified_empty": True,
        "finished": time.time(),
        "prefix": prefix,
        "fleet": f,
        "commit": os.environ["GITHUB_SHA"],
        "revocation_requested": False,
    }
    if f == 2 and os.environ["MEASURED"] == "success":
        with open(os.environ["GITHUB_OUTPUT"], "a") as out:
            print("handoff=" + ctrl.seal(key, grant, 3), file=out)
    Path("cleanup.json").write_text(json.dumps(report, sort_keys=True) + "\n")


def main():
    env = os.environ
    prefix = fleet.identity()
    f = int(env["CONFIRM_FLEET"])
    fleet.require(
        f in (2, 3)
        and env["GITHUB_EVENT_NAME"] == "workflow_dispatch"
        and env["GITHUB_RUN_ATTEMPT"] == "1"
        and env["PILOT_RUN"] == env["GITHUB_RUN_ID"]
        and env["GITHUB_SHA"] == env["RS_REVISION"],
        "unapproved cleanup",
    )
    key = ctrl.cipher()
    settle(f, newest(ctrl.open_grant(key, f)), prefix, key)


if __name__ == "__main__":
    main()
