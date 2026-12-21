"""Read-only capacity gate for the two unstarted deployments. No cloud mutation except session lifecycle."""

import json
import os
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import campaign as ctrl
import fleet
from continuation.retained import newest

SOURCE = "fbd3b603d26a64f4a2bdbc49da07af99ba55ff84"


def ready():
    rows = fleet.listing("sizes", "sizes")
    return any(
        row["slug"] == "c-4"
        and row["available"]
        and row["vcpus"] == 4
        and row["memory"] == 8192
        and set(fleet.SITES) <= set(row["regions"])
        and 0 < row["price_hourly"] <= 0.125
        for row in rows
    )


def wait_until_available(grant, deadline):
    # No Droplet or SSH-key creation while the regional catalog is incomplete.
    stable = 0
    while time.monotonic() < deadline:
        # Read-only waiting never consumes the local single-use refresh token.
        fleet.require(
            grant["expires"] > time.time() + 1000,
            "capacity not ready before handoff deadline",
        )
        os.environ["TNC_TOKEN"] = grant["access"]
        try:
            ctrl.verify_account()
            stable = stable + 1 if ready() else 0
            if stable >= 2:
                return
        except (OSError, fleet.Fail):
            stable = 0
        print("Read-only capacity checks, consecutive matches:", stable, flush=True)
        time.sleep(20 if stable else 120)
    raise RuntimeError("regional capacity wait ended with no allocation")


def main():
    env = os.environ
    f = int(env["CONFIRM_FLEET"])
    fleet.identity()
    fleet.require(
        f in (2, 3)
        and env["LAUNCHER_REVISION"] == env["GITHUB_SHA"]
        and env["GITHUB_RUN_ATTEMPT"] == "1"
        and env["GITHUB_EVENT_NAME"] == "workflow_dispatch",
        "unapproved launch",
    )
    key = ctrl.cipher()
    # The relay context is bound to the actual pinned measurement checkout.
    # The workflow revision is separately verified and recorded in the run artifacts.
    os.environ["GITHUB_SHA"] = SOURCE
    if f == 2:
        grant = json.loads(env.pop("RS_START"))
    else:
        grant = ctrl.open_grant(key, f)
    grant = newest(grant)
    wait_until_available(grant, time.monotonic() + 5 * 3600)
    with open(env["GITHUB_OUTPUT"], "a") as out:
        print("handoff=" + ctrl.seal(key, grant, f), file=out)


if __name__ == "__main__":
    main()
