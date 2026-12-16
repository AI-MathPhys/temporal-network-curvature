"""Manage SSH on exactly the eight study machines. Obtain no passwords or provider tokens."""
from pathlib import Path
import hashlib, ipaddress, json, os, subprocess,sys,time
from core.controller import parallel,check_clock
from core.design import REGIONS,write
private=Path(os.environ["LOCALAPPDATA"])/"tnc-r8-261213"
key=private/"worker"
hosts=private/"hosts"
inventory=private/"inventory.json"
prefix="tnc-r8-261213"
def command(addr,known,accept=False):
    if not ipaddress.IPv4Address(addr).is_global:raise ValueError("invalid address")
    return ["ssh","-i",str(key),"-o","BatchMode=yes","-o","IdentitiesOnly=yes","-o","ConnectTimeout=10","-o","HostKeyAlgorithms=ssh-ed25519","-o","ForwardAgent=no","-o","ClearAllForwardings=yes","-o","UserKnownHostsFile="+str(known),"-o","StrictHostKeyChecking="+("accept-new" if accept else "yes"),"root@"+addr]
def proof(h):
    slot=h['slot']
    label=f"{prefix}-{slot}-{REGIONS[slot]}"
    addr=h['public']
    known=private/(label+'.hosts')
    query='cat /root/r8-proof /etc/ssh/ssh_host_ed25519_key.pub; hostname; ip -4 -o addr show dev eth1'
    data=subprocess.check_output(command(addr,known,True)+[query],timeout=20).splitlines()
    signature,pub,name,*addresses=data
    challenge=(private/(label+'.proof')).read_bytes()
    assert hashlib.sha256(challenge+pub+b"\n").hexdigest()==signature.decode().split()[0]
    line,=known.read_bytes().splitlines()
    assert line.split()==[addr.encode(),*pub.split()[:2]]
    assert name.decode()==label
    ip,=[ipaddress.ip_interface(line.decode().split()[3]).ip for line in addresses]
    assert ip.is_private and str(ip)==h["private"]
    return line+b'\n'
def checkhost(h):
    cmd=command(h["public"],hosts)
    body='hostname; cloud-init status; nproc; cat /sys/class/net/eth1/statistics/tx_bytes; ufw status | head -1; chronyc -c tracking'
    res=subprocess.check_output(cmd+[body],text=True,timeout=25).splitlines()
    print(res[0],res[1:5],round(check_clock(res[5]),4),'ms',flush=True)
    return check_clock(res[5])
def configure(h):
    items=json.loads(inventory.read_text())
    others=[str(ipaddress.ip_address(i['private'])) for i in items if i['private']!=h['private']]
    gateway='$(curl -fsS http://169.254.169.254/metadata/v1/interfaces/private/0/ipv4/gateway)'
    line='set -eu; test "$(cloud-init status)" = "status: done"; gw='+gateway+'; '
    for ip in others:
        line+=f'ip route replace {ip}/32 via "$gw" dev eth1; ufw allow in on eth1 from {ip} to any port 31000:31127 proto tcp >/dev/null; '
    line+='ufw status | head -1'
    return subprocess.check_output(command(h['public'],hosts)+[line],text=True,timeout=65).strip()
if __name__=='__main__':
    items=json.loads(inventory.read_text())
    assert [h['region'] for h in items]==REGIONS and [h['slot'] for h in items]==list(range(8))
    if sys.argv[1]=='pin':
        data=parallel(proof,items)
        assert len({line.split()[2] for line in data})==8
        hosts.write_bytes(b''.join(data))
        print("All eight boot proofs matched")
    elif sys.argv[1]=='routes':
        print(parallel(configure,items))
    elif sys.argv[1]=='check':
        print("Maximum pair ms",sum(sorted(parallel(checkhost,items))[-2:]))
