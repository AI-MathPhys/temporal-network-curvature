from workers import *
def state(h):
    slot=h['slot']
    label=f"{prefix}-{slot}-{REGIONS[slot]}"
    cmd=command(h['public'],private/(label+'.hosts'))
    body="cloud-init status; test -f /root/r8-proof && echo proof-present; if command -v chronyc >/dev/null; then chronyc -c tracking; else tail -3 /var/log/cloud-init-output.log; fi"
    r=subprocess.run(cmd+[body],capture_output=True,text=True,timeout=20)
    print(label,r.stdout[:245])
if __name__=='__main__': parallel(state,json.loads(inventory.read_text()))
