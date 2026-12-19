"""Generate the public trajectory supplement. Never traverse inputs or private work."""
from pathlib import Path
import zipfile, csv, hashlib, sys, json, re
import pandas as pd
import numpy as np
root=Path(__file__).resolve().parent
dest=Path(sys.argv[1]).resolve()
assert not dest.is_relative_to(root) and dest.name=='atlas_v1_trajectories.zip'
registry=pd.read_csv(root/'atlas_registry.csv')
assert set(registry.source)==set(pd.read_csv(root/'sources.csv').source)
d=pd.read_csv(root/'airport/airport_spreading.csv')
q=d[d.status=='evaluated']
assert len(d)==5 and len(q)==4 and q.certified_sign.eq(0).all() and q.all_checks_pass.all()
assert d.loc[d.status!='evaluated','D_over_mu'].tolist()==[100]
assert np.allclose(q.delta_mc,np.log(q.N_mc_shuf/q.N_mc_orig))
assert np.isclose(q.loc[q.is_primary,'delta_mc'].item(),0.019893,atol=1e-6)
assert len(pd.read_csv(root/'airport/external_predictions.csv'))==1
for p in (root/'airport').glob('*.parquet'):
    a,b=pd.read_parquet(p),pd.read_csv(p.with_suffix('.csv'))
    assert a.shape==b.shape and a.columns.equals(b.columns)
    for c in a.select_dtypes('number'):
        assert np.allclose(a[c],b[c],equal_nan=True),c
payload={}
for directory in ('','particles','proximity'):
    for p in (root/directory).iterdir():
        if p.is_file() and p.suffix in {'.py','.md'}:payload[p.relative_to(root).as_posix()]=p.read_bytes()
for directory in ('results','particles/results','proximity/results','airport'):
    for p in (root/directory).rglob('*'):
        if not p.is_file():continue
        assert p.suffix in ('.csv','.json','.parquet'),p
        if p.suffix=='.csv':
            fields=set(pd.read_csv(p,nrows=0).columns)
            assert not fields.intersection({'icao24','callsign','flight_id','origin','destination','firstseen','lastseen','lat','lon','latitude','longitude','local_path'}),p
        payload[p.relative_to(root).as_posix()]=p.read_bytes()
for f in ('sources.csv','atlas_registry.csv'):
    payload[f]=(root/f).read_bytes()
payload['CODE_LICENSE.txt']=(root.parents[1]/'LICENSE').read_bytes()
payload['READ_FIRST.md']=b"""# From trajectories to encounters

This companion to Supplementary Data 1, sheets 16-20, includes code, checksums,
protocols and results. Start with FINDINGS.md and AIRPORT_ATLAS.md. Use SOURCES.md
for individual terms and attribution. The archive contains no raw trajectory arrays,
flight identities, airport legs, location histories or incomplete backup fragments.
The files under results, proximity/results, particles/results and airport are
derived tables. Do not add these denominators to the main Atlas.

For execution use the full repository at
https://github.com/AI-MathPhys/temporal-network-curvature/tree/main/experiments/trajectory_robustness
and see the three local README files. The software licence covers code only.
The original providers retain their respective rights.
"""
for k,v in payload.items():
    if not k.endswith('.parquet') and k!='package.py':
        assert not re.search(rb'(?i)[a-z]:[\\/]Users[\\/]|/home/|[?&](token|access_token)=|BEGIN [A-Z ]*PRIVATE KEY',v),k
assert len(payload)>85
payload['SHA256SUMS.txt']=''.join(hashlib.sha256(v).hexdigest()+'  '+k+'\n' for k,v in sorted(payload.items())).encode()
with zipfile.ZipFile(dest,'w') as z:
    for k,v in sorted(payload.items()):
        z.writestr(zipfile.ZipInfo(k,(2026,12,19,0,0,0)),v,compress_type=zipfile.ZIP_DEFLATED)
with zipfile.ZipFile(dest) as z:
    assert z.testzip() is None
    for row in z.read('SHA256SUMS.txt').decode().splitlines():
        h,k=row.split('  ')
        assert hashlib.sha256(z.read(k)).hexdigest()==h
print("Verified",len(payload),"archive members",dest.stat().st_size)
