"""Create the offline audit bundle. Only copies an explicit allowlist of files."""
from pathlib import Path
import zipfile, tempfile, subprocess, sys, hashlib
root=Path('do-cal2-261213')
pkg=Path("source/experiments/distributed_gossipsub")
files=[f for f in root.rglob('*') if f.is_file() and f.suffix in ('.json','.csv','.md','.gz','.stderr','.html') and f.name not in ('inventory.json','design-before-rehearsal.json')]
files+=list(map(Path,['cal2.py','cal2_details.py','cal2_sensitivity.py','cal2_grouped.py','shift_pilot.py','cal2_view.py','wan-pair-linux']))
for pattern in ('digitalocean/*.py','orchestrator/prepare_live.py','configs/protocol_fabric_live.json','peer/cmd/wan/*.go','peer/go.mod','peer/go.sum','__init__.py','orchestrator/__init__.py'):
    files.extend(pkg.glob(pattern))
files.extend(pkg.parent.glob('__init__.py'))
zipname=Path('GossipSub-calibration-2-261213.zip')
with zipfile.ZipFile(zipname,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=3) as z:
    for p in sorted(files):
        assert p.name not in ('hosts','inventory.json') and p.suffix!='.hosts'
        if p.suffix not in ('.gz',''):
            assert b'PRIVATE KEY-----' not in p.read_bytes(),p
        z.write(p,compress_type=zipfile.ZIP_STORED if p.suffix=='.gz' else zipfile.ZIP_DEFLATED)
print('size',zipname.stat().st_size,flush=True)
with tempfile.TemporaryDirectory(dir='.') as td, zipfile.ZipFile(zipname) as z:
    assert z.testzip() is None
    assert sum(n.endswith('.jsonl.gz') for n in z.namelist())==104
    assert sum(n.endswith('/checksums.json') for n in z.namelist())==52
    print(len(z.namelist()),'files, integrity OK', flush=True)
    z.extractall(td)
    repro=list(root.glob('*.csv'))+[root/'analysis.json',root/'grouped_analysis.json',root/'comparison.html']
    for p in repro:
        (Path(td)/p).write_bytes(b'')
    for script in ('cal2.py','cal2_details.py','cal2_sensitivity.py','cal2_grouped.py','cal2_view.py'):
        r=subprocess.run([sys.executable,script,'audit'],cwd=td,capture_output=True,text=True)
        if r.returncode: print(r.stderr)
        r.check_returncode()
        print(script,'replayed',flush=True)
    for p in repro:
        assert (Path(td)/p).read_bytes()==p.read_bytes(), p
        print(p,'matched exactly')
print('SHA-256',hashlib.sha256(zipname.read_bytes()).hexdigest())


