"""Optional read-only account preflight. Never sends credentials to the workers."""

import argparse
import json
import os
import urllib.request
from getpass import getpass

from .design import HOSTS


def describe(fetch):
    account = fetch("/account")["account"]
    used = fetch("/droplets?per_page=1")["meta"]["total"]
    free = account["droplet_limit"] - used
    sizes = {}
    for page in range(1, 101):
        data = fetch(f"/sizes?per_page=200&page={page}")
        sizes.update({s["slug"]: s for s in data["sizes"]})
        if "next" not in data.get("links", {}).get("pages", {}):
            break
    size = sizes.get("c-4", {})
    keys = fetch("/account/keys?per_page=200")["ssh_keys"]
    ok = (
        account["status"] == "active"
        and size.get("available", False)
        and (
            size.get("vcpus") == 4
            and size.get("memory") == 8192
            and size.get("disk", 0) >= 10
        )
    )
    return {
        "status": account["status"],
        "unused_slots": free,
        "ssh_key_ids": [k["id"] for k in keys],
        "hourly_usd": size.get("price_hourly"),
        "advertised_layouts": {
            layout: bool(
                ok and free >= len(hosts) and set(hosts) <= set(size.get("regions", []))
            )
            for layout, hosts in HOSTS.items()
        },
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--read-account", action="store_true")
    args = p.parse_args()
    if not args.read_account:
        print("Offline. No account queried. Use --read-account to check eligibility.")
        return
    token = os.getenv("DIGITALOCEAN_TOKEN") or getpass("DigitalOcean read-only token: ")
    if not token:
        raise SystemExit("No token")
    client = urllib.request.build_opener(urllib.request.HTTPRedirectHandler)

    def fetch(path):
        req = urllib.request.Request(
            "https://api.digitalocean.com/v2" + path, method="GET"
        )
        req.add_unredirected_header("Authorization", "Bearer " + token)
        with client.open(req, timeout=15) as result:
            return json.load(result)

    print(json.dumps(describe(fetch), indent=2))


if __name__ == "__main__":
    main()
