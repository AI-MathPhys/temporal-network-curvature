import secrets, ipaddress, sys
from workers import private, prefix, REGIONS


def prepare(operator):
    assert ipaddress.ip_address(operator).is_global
    for slot, region in enumerate(REGIONS):
        label = f"{prefix}-{slot}-{region}"
        proof = private / (label + ".proof")
        if not proof.exists():
            proof.write_bytes(secrets.token_hex(24).encode())
        script = f"""#!/bin/bash
set -eu
umask 077
(printf %s {proof.read_text()}; cat /etc/ssh/ssh_host_ed25519_key.pub) | sha256sum > /root/r8-proof.tmp
mv /root/r8-proof.tmp /root/r8-proof
ufw allow from {operator} to any port 22 proto tcp
ufw --force enable
export DEBIAN_FRONTEND=noninteractive
umask 022
apt-get -o Acquire::Retries=3 update
apt-get -o DPkg::Lock::Timeout=90 -y --no-install-recommends install chrony wireguard-tools
umask 022
for src in time.apple.com time.cloudflare.com time.google.com time2.google.com time3.google.com time4.google.com time.aws.com; do
    echo "server $src iburst minpoll 4 maxpoll 6"
done > /etc/chrony/sources.d/tnc.sources
systemctl restart chrony
"""
        (private / (label + ".sh")).write_bytes(script.encode())


if __name__ == "__main__":
    prepare(sys.argv[1])
