"""Sequential, manually dispatched F1-F3. Keep grant material out of measurement artifacts."""

import base64
import json
import os
import time
import urllib.parse
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request, build_opener

from cryptography.hazmat.primitives.ciphers.aead import AESGCM

import fleet
from fleet import require

PLAN = "d07f35edbf575f5b1b7025339d9d95b9579c1774cd3ce5a871ef8960d2e45261"
AUTH = "https://cloud.digitalocean.com/v1/oauth/"
E = os.environ


def bound(f):
    return (
        fleet.REPO + ":" + E["GITHUB_RUN_ID"] + ":" + E["GITHUB_SHA"] + ":" + str(f)
    ).encode()


def cipher():
    return AESGCM(base64.b64decode(E.pop("RS_TRANSPORT"), validate=True))


def seal(key, grant, f):
    iv = os.urandom(12)
    return base64.b64encode(
        iv + key.encrypt(iv, json.dumps(grant).encode(), bound(f))
    ).decode()


def open_grant(key, f):
    initial = E.pop("RS_START", "")
    if f == 1:
        return json.loads(initial)
    raw = base64.b64decode(E.pop("RS_HANDOFF"), validate=True)
    return json.loads(key.decrypt(raw[:12], raw[12:], bound(f)))


def oauth(action, fields, token=None):
    headers = {} if not token else {"Authorization": "Bearer " + token}
    req = Request(
        AUTH + action,
        data=urllib.parse.urlencode(fields).encode(),
        headers=headers,
        method="POST",
    )
    with build_opener(fleet.NoRedirect()).open(req, timeout=25) as response:
        return (
            json.loads(response.read() or b"{}")
            if action == "token"
            else response.status
        )


def refresh(g):
    result = oauth(
        "token",
        {
            "grant_type": "refresh_token",
            "client_id": g["client"],
            "refresh_token": g["refresh"],
        },
    )
    require(
        result["access_token"].startswith("doo_v1_") and result["refresh_token"],
        "OAuth renewal failed",
    )
    return {
        "access": result["access_token"],
        "refresh": result["refresh_token"],
        "client": g["client"],
        "expires": time.time() + int(result["expires_in"]),
    }


def verify_account():
    a = fleet.request("/account")["account"]
    require(
        a["status"] == "active" and a["team"]["name"] == E["RS_TEAM"], "account differs"
    )


def revoke(g):
    # Revoke renewal first, then independently verify loss of API access.
    for value, hint in [(g["refresh"], "refresh_token"), (g["access"], "access_token")]:
        try:
            oauth(
                "revoke",
                {"token": value, "client_id": g["client"], "token_type_hint": hint},
                g["access"],
            )
        except HTTPError as e:
            if e.code not in (400, 401):
                raise
    check = Request(
        "https://api.digitalocean.com/v2/droplets?per_page=1",
        headers={"Authorization": "Bearer " + g["access"]},
    )
    for _ in range(6):
        try:
            with build_opener(fleet.NoRedirect()).open(check, timeout=15):
                pass
        except HTTPError as e:
            if e.code == 401:
                print("Revoked temporary grant, verified HTTP 401", flush=True)
                return
            raise
        time.sleep(5)
    raise RuntimeError("check revocation")


def run(f, g, prefix):
    import hosted

    require(
        hosted.digest(Path("confirmation/plan.json").read_bytes()) == PLAN,
        "wrong study lock",
    )
    require(g["expires"] > time.time() + 600, "insufficient time for startup")
    E["TNC_TOKEN"] = g["access"]
    verify_account()
    for _ in range(80):
        sizes = fleet.listing("sizes", "sizes")
        if any(
            s["slug"] == "c-4"
            and s["available"]
            and set(fleet.SITES) <= set(s["regions"])
            and s["price_hourly"] <= 0.125
            for s in sizes
        ):
            break
        require(
            time.time() + 700 < g["expires"],
            "capacity wait expired before provisioning",
        )
        print("Waiting for the four specified sites", flush=True)
        time.sleep(30)
    hosted.setup(prefix, f, PLAN)


def settle(f, g, prefix, key):
    # A different hosted job performs deletion even if the worker runner has failed.
    if time.time() + 900 >= g["expires"]:
        for a in range(5):
            try:
                g = refresh(g)
                break
            except (OSError, ValueError):
                if a == 4:
                    raise
                time.sleep(10)
    E["TNC_TOKEN"] = g["access"]
    for a in range(3):
        try:
            verify_account()
            fleet.cleanup(prefix)
            break
        except (OSError, fleet.Fail):
            if a == 2:
                raise
            time.sleep(10)
    report = {
        "verified_empty": True,
        "finished": time.time(),
        "prefix": prefix,
        "fleet": f,
        "commit": E["GITHUB_SHA"],
    }
    if f < 3 and E["MEASURED"] == "success":
        with open(E["GITHUB_OUTPUT"], "a") as out:
            print("handoff=" + seal(key, g, f + 1), file=out)
    else:
        revoke(g)
        report["revocation_verified"] = True
    Path("cleanup.json").write_text(json.dumps(report, sort_keys=True) + "\n")


def main():
    import sys

    f = int(E["CONFIRM_FLEET"])
    prefix = fleet.identity()
    require(
        E["GITHUB_EVENT_NAME"] == "workflow_dispatch"
        and E["GITHUB_RUN_ATTEMPT"] == "1"
        and E["PILOT_RUN"] == E["GITHUB_RUN_ID"]
        and E["GITHUB_SHA"] == E["RS_REVISION"],
        "unauthorized revision",
    )
    key = cipher()
    g = open_grant(key, f)
    if sys.argv[1:] == ["measure"]:
        # Keep renewal credentials away from the measurement subprocesses.
        g.pop("refresh")
        run(f, g, prefix)
    elif sys.argv[1:] == ["settle"]:
        settle(f, g, prefix, key)
    else:
        raise ValueError("no such stage")


if __name__ == "__main__":
    main()
