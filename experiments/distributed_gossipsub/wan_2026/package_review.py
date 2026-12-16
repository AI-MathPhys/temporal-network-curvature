from pathlib import Path
import json, hashlib,zipfile
root=Path('..')
src=Path('experiments/distributed_gossipsub')
out=root/'do-plans'
def sha(path):
 return hashlib.sha256(path.read_bytes()).hexdigest()
rehearsals=root/'rehearsals'
entries=sorted((rehearsals/'connectivity').glob('*/summary.json'))+sorted(rehearsals.glob('final-*/summary.json'))
lines=['# DigitalOcean local validation','', 'Rehearsals on one Windows workstation using separate processes over loopback. No DigitalOcean resources, cloud measurements or frozen live predictions.','', 'The two full synchronized checks exercise the maximum 128-peer configuration, K=2. The full F0 check exercises 16 peers with regular publishing, no validator cap and standard warmup. Short checks use 48 messages and a shorter warmup. They are stress checks only. Each row uses the final worker build.', '', '| Layout | Protocol | Messages published / planned | Mesh | Median error (ms) | p95 error (ms) | Quality |','|---|---|---:|---|---:|---:|---|']
for p in entries:
 manifest=json.loads((p.parent/'manifest.json').read_text())
 assert manifest['mode']=='loopback_rehearsal' and manifest['worker']==sha(root/'wan.exe')
 checks=json.loads((p.parent/'checksums.json').read_text())
 assert all(sha(p.parent/k)==v for k,v in checks.items())
 d=json.loads(p.read_text())
 lines.append("| {workers} workers | {run} | {pub} / {scheduled} | {mesh_connected} | {phase_median_ms:.3f} | {phase_p95_ms:.3f} | {q} |".format(**d,pub=d['counts']['published'],q="Pass" if d['quality_ok'] else "Review"))
lines+=['','The target is median ≤1 ms and p95 ≤3 ms. Report all final-run checks, including timing misses. Earlier experimental builds and incomplete diagnostics are retained under rehearsals outside the package. Raw files are accompanied by SHA-256 checksums.','', 'Each full campaign starts with an infrastructure gate. Clock uncertainty across VMs, Linux timing, quota, cloud-init, network routes, host verification, actual peering charges and 140 ms reach under WAN delay remain unverified.','', 'Local checks passed for Python (12 tests), Ruff, Go vet, Windows / Linux amd64 compilation, Terraform validate and four mock-provider tests.','', '## Worker SHA-256','']
for name in ['wan.exe','wan-linux']:
 lines.append('* '+name+' '+sha(root/name))
for folder in ['primary','robust']:
 for filename,digest in json.loads((out/folder/'hashes.json').read_text()).items():
  assert digest==sha(out/folder/filename)
(out/'VALIDATION.md').write_text('\n'.join(lines)+'\n',encoding='utf-8')
files=[*src.glob('digitalocean/*.py'),src/'digitalocean/README.md',src/'digitalocean/.gitignore',*src.glob('digitalocean/infra/*.tf'),*src.glob('digitalocean/infra/*.tftest.hcl'),src/'digitalocean/infra/.terraform.lock.hcl',src/'configs/protocol_fabric_live.json',src/'orchestrator/prepare_live.py',src/'peer/cmd/wan/main.go',src/'peer/go.sum',src/'peer/go.mod',Path('tests/test_do_gossip.py'),Path('tests/test_fabric_live_setup.py'),src/'orchestrator/provision.py',Path('LICENSE')]
with zipfile.ZipFile(root/'GossipSub-DigitalOcean.zip','x',compression=zipfile.ZIP_DEFLATED) as z:
 for p in files: z.write(p,'source/'+p.as_posix())
 for p in out.rglob('*'):
  if p.is_file():z.write(p,p.relative_to(root).as_posix())
 for p in entries:
  for f in p.parent.iterdir():z.write(f,f.relative_to(root).as_posix())
with zipfile.ZipFile(root/'GossipSub-DigitalOcean.zip') as z:
 assert not z.testzip()
 print(len(z.namelist()),len(entries))
