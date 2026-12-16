"""Enable the four-region WireGuard deployment only on the pinned campaign workers."""

import subprocess, sys, json, ipaddress, time
from workers import inventory, command, hosts, parallel, REGIONS, write, private
from launch import owned
import base64, shlex

items = json.loads(inventory.read_text())
assert [h["region"] for h in items] == REGIONS and [h["slot"] for h in items] == list(
    range(8)
)


def remote(h, script):
    p = subprocess.run(
        command(h["public"], hosts) + ["set -eu; " + script],
        capture_output=True,
        text=True,
        timeout=150,
    )
    if p.returncode:
        raise RuntimeError((h["slot"], p.stderr[-350:]))
    return p.stdout.strip()


def tunnel(h):
    return "10.77.0." + str(h["slot"] + 1)


def setup(h):
    pub = remote(
        h,
        'test "$(cloud-init status)" = "status: done"; command -v wg >/dev/null || DEBIAN_FRONTEND=noninteractive apt-get -q -y --no-install-recommends install wireguard-tools >/dev/null; umask 077; test -s /root/r8-wg || wg genkey >/root/r8-wg; wg pubkey </root/r8-wg',
    )
    pub = pub.splitlines()[-1]
    assert len(base64.b64decode(pub, validate=True)) == 32
    return pub


def attach(h):
    cmds = [
        'ufw status | grep -qx "Status: active"',
        "ip link show wg0 >/dev/null 2>&1 || ip link add dev wg0 type wireguard",
        "ip address replace " + tunnel(h) + "/24 dev wg0",
        "wg set wg0 private-key /root/r8-wg listen-port 51820",
        "ip link set mtu 1380 up dev wg0",
    ]
    for other, pub in zip(items, pubs, strict=True):
        if h == other:
            continue
        addr = ipaddress.IPv4Address(other["public"])
        assert addr.is_global
        cmds += [
            f"ufw allow in on eth0 from {addr} to any port 51820 proto udp >/dev/null",
            f"wg set wg0 peer {shlex.quote(pub)} allowed-ips {tunnel(other)}/32 endpoint {addr}:51820",
        ]
    cmds += [
        "ufw allow in on wg0 from 10.77.0.0/24 to any port 31000:31127 proto tcp >/dev/null",
        'test "$(wg show wg0 peers | wc -l)" -eq 7',
    ]
    remote(h, "; ".join(cmds))


def probe_once(h):
    lines = [
        "ping -I wg0 -c 2 -W 2 " + tunnel(x) + " >/dev/null" for x in items if x != h
    ]
    data = remote(h, "; ".join(lines + ["wg show wg0 latest-handshakes"]))
    assert len(data.splitlines()) == 7 and all(
        int(line.split()[1]) > 0 for line in data.splitlines()
    )
    return h["slot"]


def probe(h):
    for i in range(5):
        try:
            return probe_once(h)
        except (RuntimeError, AssertionError, subprocess.TimeoutExpired) as e:
            print("Reachability check", h["slot"], i+1, type(e).__name__, flush=True)
            if i==4:
                raise
            time.sleep(4)

if __name__ == "__main__":
    live = owned()
    assert len(live) == 8 and all(
        any(ip["ip_address"] == items[i]["public"] for ip in h["networks"]["v4"])
        for i, h in live.items()
    )
    if sys.argv[1] == "enable":
        pubs = parallel(setup, items)
        assert len(set(pubs)) == 8
        print("WireGuard installed, unique host keys", flush=True)
        parallel(attach, items)
        time.sleep(6)
    print("All seven peers reached from slots", parallel(probe, items))
    rows = [dict(x, private=tunnel(x), size="c-4") for x in items]
    file = private / "wg.json"
    if not file.exists():
        write(file, rows)
    assert json.loads(file.read_text()) == rows
