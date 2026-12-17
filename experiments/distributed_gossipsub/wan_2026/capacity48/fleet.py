"""DigitalOcean lifecycle for a manual GitHub-hosted pilot. No local launch entry point."""

import hashlib
import ipaddress
import json
import os
import re
import secrets
import subprocess
import sys
import time
from concurrent import futures
from urllib.error import HTTPError
from urllib.request import HTTPRedirectHandler, Request, build_opener

SITES = ["sfo2", "nyc1", "tor1", "lon1"] * 2
REPO = "AI-MathPhys/temporal-network-curvature"
MAX_AGE = 95 * 60


def machine(prefix):
    return "s-4vcpu-8gb", 0.07143


class Fail(RuntimeError):
    pass


def require(ok, why):
    if not ok:
        raise Fail(why)


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, *a, **kw):
        return None


def identity():
    env = os.environ
    require(
        env.get("GITHUB_ACTIONS") == "true"
        and env.get("GITHUB_REPOSITORY", "").lower() == REPO.lower()
        and env.get("GITHUB_REF") == "refs/heads/main"
        and env.get("RUNNER_ENVIRONMENT") == "github-hosted",
        "hosted main branch only",
    )
    run = env["PILOT_RUN"]
    attempt = env["PILOT_ATTEMPT"]
    require(run.isdigit() and attempt == "1", "no repeat or untrusted run ID")
    return (
        "tncb-"
        + hashlib.sha256((REPO + ":" + run + ":" + attempt).encode()).hexdigest()[:20]
    )


def request(path, method="GET", payload=None):
    require(path.startswith("/") and ".." not in path, "invalid API route")
    req = Request(
        "https://api.digitalocean.com/v2" + path,
        data=None if payload is None else json.dumps(payload).encode(),
        method=method,
        headers={
            "Authorization": "Bearer " + os.environ["TNC_TOKEN"],
            "Content-Type": "application/json",
        },
    )
    try:
        with build_opener(NoRedirect()).open(req, timeout=20) as r:
            return json.loads(r.read() or b"{}")
    except HTTPError as ex:
        if ex.code == 404 and method == "DELETE":
            return {}
        raise Fail(
            f"DigitalOcean {method} {path.split('?')[0]} returned {ex.code}"
        ) from None


def listing(path, key):
    all_rows = []
    for page in range(1, 101):
        resp = request(f"/{path}?per_page=200&page={page}")
        all_rows.extend(resp[key])
        if not resp.get("links", {}).get("pages", {}).get("next"):
            return all_rows
    raise Fail("pagination bound")


def inventory(prefix):
    rows = listing("droplets", "droplets")
    targets = {}
    for item in rows:
        for slot, site in enumerate(SITES):
            if item["name"] != prefix + "-" + site + "-" + str(slot):
                continue
            require(
                item["size_slug"] == machine(prefix)[0]
                and item["region"]["slug"] == site
                and slot not in targets,
                "ambiguous VM ownership",
            )
            targets[slot] = item
    keys = [x for x in listing("account/keys", "ssh_keys") if x["name"] == prefix]
    require(
        len(keys) <= 1
        and all(x["public_key"].strip().endswith(" " + prefix) for x in keys),
        "ambiguous key ownership",
    )
    return targets, keys, len(rows)


def preflight(prefix):
    fleet, keys, total = inventory(prefix)
    require(not fleet and not keys, "run namespace already in use")
    account = request("/account")["account"]
    require(
        account["status"] == "active" and account["droplet_limit"] - total >= 8,
        "insufficient quota",
    )
    slug, hourly = machine(prefix)
    catalog = listing("sizes", "sizes")
    sizes = [s for s in catalog if s["slug"] == slug]
    for s in catalog:
        if (
            s["available"]
            and s["vcpus"] >= 4
            and s["memory"] >= 8192
            and s["price_hourly"] <= 0.36
            and (s["slug"].endswith("-intel") or s["slug"] in ("s-4vcpu-8gb", "c-4"))
        ):
            print(
                "Option",
                s["slug"],
                s["price_hourly"],
                "missing",
                sorted(set(SITES) - set(s["regions"])),
                "same metro alternatives",
                sorted(set(["nyc2", "nyc3", "sfo2", "sfo1"]) & set(s["regions"])),
                flush=True,
            )
    for size in sizes:
        print(
            "Catalog",
            slug,
            "available",
            size["available"],
            "rate",
            size["price_hourly"],
            "USD/h, missing sites",
            sorted(set(SITES) - set(size["regions"])),
            flush=True,
        )
    if not sizes:
        print("Catalog has no entry for", slug, flush=True)
    require(
        len(sizes) == 1
        and sizes[0]["available"]
        and set(SITES) <= set(sizes[0]["regions"])
        and sizes[0]["vcpus"] == 4
        and sizes[0]["memory"] == 8192
        and 0 < sizes[0]["price_hourly"] <= hourly,
        "capacity or rate mismatch",
    )


def cleanup(prefix, pause=time.sleep):
    require(re.fullmatch(r"tncb-[0-9a-f]{20}", prefix), "invalid cleanup identity")
    empty = 0
    for _ in range(15):
        try:
            fleet, keys, _ = inventory(prefix)
            for vm in fleet.values():
                request("/droplets/" + str(int(vm["id"])), "DELETE")
            for key in keys:
                request("/account/keys/" + str(int(key["id"])), "DELETE")
            empty = empty + 1 if not fleet and not keys else 0
            if empty == 2:
                print("Verified removal of run VMs and key", prefix, flush=True)
                return
        except (Fail, OSError, ValueError, KeyError, TypeError) as e:
            empty = 0
            print("Cleanup recheck", type(e).__name__, flush=True)
        pause(10)
    raise Fail("Verify removal in DigitalOcean for " + prefix)


def parallel(fn, items):
    with futures.ThreadPoolExecutor(8) as pool:
        return list(pool.map(fn, items))


def env_clean():
    return {
        k: v
        for k, v in os.environ.items()
        if k in ("PATH", "HOME", "LANG", "LC_ALL", "OPENBLAS_NUM_THREADS")
    }


def run(cmd, timeout=60, data=None):
    r = subprocess.run(
        cmd,
        input=data,
        capture_output=True,
        timeout=timeout,
        env=env_clean(),
        check=False,
    )
    require(not r.returncode, "command failed: " + cmd[0])
    return r.stdout.strip()


def ip(vm):
    (addr,) = [
        row["ip_address"] for row in vm["networks"]["v4"] if row["type"] == "public"
    ]
    require(ipaddress.IPv4Address(addr).is_global, "non-public VM endpoint")
    return addr


def overlay(i):
    return "10.77.1." + str(i + 1)


def ssh(state, i, accept=False):
    return [
        "ssh",
        "-F",
        "/dev/null",
        "-i",
        str(state / "runkey"),
        "-o",
        "IdentitiesOnly=yes",
        "-o",
        "BatchMode=yes",
        "-o",
        "ForwardAgent=no",
        "-o",
        "ClearAllForwardings=yes",
        "-o",
        "ConnectTimeout=8",
        "-o",
        "ServerAliveInterval=10",
        "-o",
        "ServerAliveCountMax=3",
        "-o",
        "HostKeyAlgorithms=ssh-ed25519",
        "-o",
        "UserKnownHostsFile=" + str(state / f"host{i}"),
        "-o",
        "StrictHostKeyChecking=" + ("accept-new" if accept else "yes"),
        "root@" + (state / f"ip{i}").read_text(),
    ]


def remote(state, i, cmd, **kw):
    return run(ssh(state, i) + ["set -eu; " + cmd], **kw)


def bootstrap(addr, nonce, site):
    zone = {"sfo2": "us", "nyc1": "us", "lon1": "uk", "tor1": "ca"}[site]
    # Regional public NTP sources seen in the December shared study.
    # Chrony still decides which sources are usable. No forced offsets.
    nearby = {
        "sfo2": "17.253.16.253 17.253.4.45",
        "nyc1": "17.253.2.45 17.253.2.37",
        "tor1": "167.160.187.179",
        "lon1": "17.253.28.45 17.253.28.37",
    }[site]
    require(
        ipaddress.IPv4Address(addr).is_global and re.fullmatch("[a-f0-9]{64}", nonce),
        "bad startup material",
    )
    return f"""#!/bin/bash
set -eu
umask 077
(printf %s {nonce}; cat /etc/ssh/ssh_host_ed25519_key.pub) | sha256sum >/root/proof.new
mv /root/proof.new /root/proof
ufw allow from {addr} to any port 22 proto tcp
ufw --force enable
umask 022
export DEBIAN_FRONTEND=noninteractive
apt-get -o Acquire::Retries=3 update
apt-get -o DPkg::Lock::Timeout=90 install -y --no-install-recommends wireguard-tools chrony
for src in time.apple.com time.cloudflare.com time.google.com time2.google.com time3.google.com time4.google.com time.aws.com; do
 echo "server $src iburst minpoll 4 maxpoll 6"
done > /etc/chrony/sources.d/tncb.sources
for src in {nearby}; do
 echo "server $src iburst minpoll 6 maxpoll 6"
done >> /etc/chrony/sources.d/tncb.sources
echo "pool {zone}.pool.ntp.org iburst maxsources 4" >> /etc/chrony/sources.d/tncb.sources
for i in 0 1 2 3; do
 echo "server $i.{zone}.pool.ntp.org iburst" >> /etc/chrony/sources.d/tncb.sources
done
systemctl restart chrony
umask 077
wg genkey >/root/wg-secret
touch /root/ready
"""


def provision(state, prefix, addr, binary):
    run(
        [
            "ssh-keygen",
            "-q",
            "-t",
            "ed25519",
            "-N",
            "",
            "-C",
            prefix,
            "-f",
            str(state / "runkey"),
        ]
    )
    public = (state / "runkey.pub").read_text().strip()
    kid = request("/account/keys", "POST", {"name": prefix, "public_key": public})[
        "ssh_key"
    ]["id"]
    for _ in range(15):
        _, keys, _ = inventory(prefix)
        if keys and keys[0]["id"] == kid and keys[0]["public_key"].strip() == public:
            break
        time.sleep(3)
    else:
        raise Fail("key registration not confirmed")
    nonces = [secrets.token_hex(32) for _ in SITES]
    ids = []
    for i, site in enumerate(SITES):
        body = {
            "name": prefix + "-" + site + "-" + str(i),
            "region": site,
            "size": machine(prefix)[0],
            "image": "ubuntu-24-04-x64",
            "backups": False,
            "ipv6": False,
            "ssh_keys": [kid],
            "user_data": bootstrap(addr, nonces[i], site),
        }
        ids.append(request("/droplets", "POST", body)["droplet"]["id"])
    for _ in range(35):
        fleet, _, _ = inventory(prefix)
        if len(fleet) == 8 and all(h["status"] == "active" for h in fleet.values()):
            break
        time.sleep(6)
    else:
        raise Fail("fleet startup timeout")
    for i, vm in fleet.items():
        require(
            vm["id"] == ids[i]
            and vm["vcpus"] == 4
            and vm["memory"] == 8192
            and "backups" not in vm["features"],
            "wrong VM",
        )
        (state / f"ip{i}").write_text(ip(vm))

    def pin(i):
        for _ in range(60):
            try:
                data = run(
                    ssh(state, i, True)
                    + [
                        "test -e /root/ready && cat /root/proof /etc/ssh/ssh_host_ed25519_key.pub && hostname"
                    ],
                    15,
                )
            except (Fail, subprocess.TimeoutExpired):
                time.sleep(5)
                continue
            proof, pub, name = data.splitlines()
            require(
                name.decode() == prefix + "-" + SITES[i] + "-" + str(i)
                and proof.split()[0].decode()
                == hashlib.sha256(nonces[i].encode() + pub + b"\n").hexdigest(),
                "boot proof",
            )
            require(
                (state / f"host{i}").read_bytes().split()[1:3] == pub.split()[:2],
                "pin mismatch",
            )
            return remote(
                state,
                i,
                'cloud-init status --wait >/dev/null; ufw status | grep -q "Status: active"; wg pubkey </root/wg-secret',
                timeout=120,
            ).decode()
        raise Fail("boot timeout")

    pubs = parallel(pin, range(8))
    require(
        len(set(pubs)) == 8
        and all(re.fullmatch("[a-zA-Z0-9+/]{43}=", k) for k in pubs),
        "invalid tunnel keys",
    )
    data = binary.read_bytes()

    def link(i):
        script = [
            "ip link add wg0 type wireguard",
            f"ip address add {overlay(i)}/24 dev wg0",
            "wg set wg0 private-key /root/wg-secret listen-port 51820",
            "ip link set mtu 1380 up dev wg0",
        ]
        for j in range(8):
            if j == i:
                continue
            host = ip(fleet[j])
            script.extend(
                [
                    f"ufw allow in on eth0 from {host} to any port 51820 proto udp >/dev/null",
                    f"wg set wg0 peer {pubs[j]} allowed-ips {overlay(j)}/32 endpoint {host}:51820",
                ]
            )
        script.append(
            "ufw allow in on wg0 from 10.77.1.0/24 to any port 31000:31031 proto tcp >/dev/null"
        )
        remote(state, i, "; ".join(script))
        got = remote(
            state,
            i,
            "cat >/root/pilot; chmod 700 /root/pilot; sha256sum /root/pilot",
            data=data,
            timeout=160,
        )
        require(
            got.split()[0].decode() == hashlib.sha256(data).hexdigest(), "binary copy"
        )

    parallel(link, range(8))

    def probe(i):
        for _ in range(5):
            try:
                remote(
                    state,
                    i,
                    "; ".join(
                        "ping -I wg0 -c 2 -W 2 " + overlay(j) + " >/dev/null"
                        for j in range(8)
                        if j != i
                    ),
                )
                return
            except Fail:
                time.sleep(4)
        raise Fail("overlay incomplete")

    parallel(probe, range(8))


if __name__ == "__main__":
    require(sys.argv[1:] == ["cleanup"], "cleanup only")
    cleanup(identity())
