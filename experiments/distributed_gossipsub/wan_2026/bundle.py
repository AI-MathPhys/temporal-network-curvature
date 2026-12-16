from pathlib import Path
import json, hashlib,zipfile
root=Path('..')
src=Path('experiments/distributed_gossipsub')
out=root/'do-plans'
def sha(path):
 return hashlib.sha256(path.read_bytes()).hexdigest()
rehearsals=root/'rehearsals'
entries=sorted((rehearsals/'connectivity').glob('*/summary.json'))+sorted(rehearsals.glob('final-*/summary.json'))
lines=['# DigitalOcean local validation','', 'Rehearsals on one Windows workstation using separate processes over loopback. No DigitalOcean resources, cloud measurements or frozen live predictions.','', 'The full synchronized checks exercise the maximum 128-peer configuration, K=2. Full F0 uses the pilot workload at 16 peers. The full F0 check exercises 16 peers with regular publishing, no validator cap and standard warmup. Short checks use 48 messages and a shorter warmup. They are stress checks only. The first group shows the original Go timer. The second uses a Windows-specific high-resolution wait. The Linux scheduler is unchanged.', '', '| Layout | Protocol | Messages published / planned | Mesh | Median error (ms) | p95 error (ms) | Quality |','|---|---|---:|---|---:|---:|---|']
current=sorted((rehearsals/'timer').glob('*/summary.json'))+sorted(rehearsals.glob('timer-*/summary.json'))
assert len(entries)==11 and len(current)>=9
entries+=current
for p in entries:
 if p==current[0]:
  lines+=['','## Windows timer retest','',*lines[6:8]]
 manifest=json.loads((p.parent/'manifest.json').read_text())
 assert manifest['mode']=='loopback_rehearsal' and (p not in current or manifest['worker']==sha(root/'wan.exe'))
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
files=[*src.glob('digitalocean/*.py'),src/'digitalocean/README.md',src/'digitalocean/.gitignore',*src.glob('digitalocean/infra/*.tf'),*src.glob('digitalocean/infra/*.tftest.hcl'),src/'digitalocean/infra/.terraform.lock.hcl',src/'configs/protocol_fabric_live.json',src/'orchestrator/prepare_live.py',*src.glob('peer/cmd/wan/*.go'),src/'peer/go.sum',src/'peer/go.mod',Path('tests/test_do_gossip.py'),Path('tests/test_fabric_live_setup.py'),src/'orchestrator/provision.py',Path('tests/test_fabric_live_setup.py'),src/'orchestrator/provision.py',Path('LICENSE')]
with zipfile.ZipFile(root/'GossipSub-DigitalOcean.zip','w',compression=zipfile.ZIP_DEFLATED) as z:
 for p in dict.fromkeys(files): z.write(p,'source/'+p.as_posix())
 z.write(root/'Check-DigitalOcean.ps1','Check-DigitalOcean.ps1')
 for p in out.rglob('*'):
  if p.is_file():z.write(p,p.relative_to(root).as_posix())
 for p in entries:
  for f in p.parent.iterdir():z.write(f,f.relative_to(root).as_posix())
with zipfile.ZipFile(root/'GossipSub-DigitalOcean.zip') as z:
 assert not z.testzip()
 assert len(z.namelist())==len(set(z.namelist()))
 print(len(z.namelist()),len(entries))
