from archive_910001 import *
a=read(ev/'next_receipts.json')
for i,eid,t in json.loads(r'''[[28,"6b202723809a4d4ef644225a","2026-12-14T17:28:03.489Z"],[29,"6b20274530d01d77622190a8","2026-12-14T17:28:37.105Z"],[30,"6b202767809a4d4ef644225d","2026-12-14T17:29:10.929Z"],[31,"6b20278d30d01d77622190ab","2026-12-14T17:29:49.044Z"],[32,"6b2027ae30d01d77622190ae","2026-12-14T17:30:22.703Z"],[33,"6b2027d0809a4d4ef6442260","2026-12-14T17:30:56.321Z"],[34,"6b2027f1809a4d4ef6442261","2026-12-14T17:31:29.814Z"],[35,"6b202813809a4d4ef6442264","2026-12-14T17:32:03.310Z"]]'''):
    r=rows[i+4]
    assert not r['portal_experiment_id'] or r['portal_experiment_id']==eid
    assert re.fullmatch('[0-9a-f]{24}',eid)
    assert r['title'] not in a or a[r['title']][0]==eid
    a[r['title']]=[eid,t]
assert len(set(x[0] for x in a.values()))==len(a)
write(ev/'next_receipts.json',a)
print(len(a),'recorded')
print([r['title'].split(' ')[2] for r in rows[4:]])
