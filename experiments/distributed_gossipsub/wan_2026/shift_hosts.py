"""Verify the two temporary workers' SSH identities against their boot proofs."""
import hashlib
import ipaddress
import json
from pathlib import Path
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

root = Path(__file__).resolve().parent / "do-pilot-261213"
key = Path.home() / ".ssh" / "tnc-pilot-261213"


def verify(item):
    site, addr, net = item
    assert ipaddress.IPv4Address(addr).is_global
    known = root / (site + ".hosts")
    args = ["ssh", "-o", "BatchMode=yes", "-i", str(key), "-o", "IdentitiesOnly=yes",
            "-o", "ConnectTimeout=10", "-o", "HostKeyAlgorithms=ssh-ed25519",
            "-o", "ForwardAgent=no", "-o", "ClearAllForwardings=yes",
            "-o", "UserKnownHostsFile=" + str(known), "-o", "StrictHostKeyChecking=accept-new", "root@" + addr]
    payload = subprocess.check_output(args + ["cat /root/pilot-proof /etc/ssh/ssh_host_ed25519_key.pub; hostname; ip -4 -o addr show scope global"],timeout=25)
    proof, pub, name, *ips = payload.splitlines()
    host = known.read_bytes().splitlines()
    assert len(host) == 1 and host[0].split() == [addr.encode(), *pub.split()[:2]]
    challenge = ("pilot-84d5dcc048f930de0ffed2e9e585317b-" + site).encode()
    if hashlib.sha256(challenge + pub + b"\n").hexdigest() != proof.decode().split()[0]:
        raise ValueError("unverified host")
    assert name.decode() == "tnc-pilot-261213-" + site
    private, = [str(ip.ip) for line in ips if (ip := ipaddress.ip_interface(line.decode().split()[3])).ip in ipaddress.ip_network(net)]
    print(site, "boot proof verified", private)
    return {"public":addr, "region":site, "private":private}


if __name__ == "__main__":
    west, east = sys.argv[1:]
    with ThreadPoolExecutor(2) as pool:
        inv = list(pool.map(verify, [("sfo3",west,"10.124.0.0/20"),("nyc3",east,"10.108.0.0/20")]))
    (root / "hosts").write_bytes(b"".join((root/(h["region"]+".hosts")).read_bytes().strip()+b"\n" for h in inv))
    (root / "inventory.json").write_text(json.dumps(inv))

