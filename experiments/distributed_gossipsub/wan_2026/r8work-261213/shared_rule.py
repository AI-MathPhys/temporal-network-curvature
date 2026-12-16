"""Alternative acceptance rule for shared CPUs. Original 'quality_ok' always preserved."""
def eligible(s):
    c=s['counts']
    assert len(s['host_stats'])==8
    strict=all(h['median_ms']<=1 and h['p95_ms']<=3 for h in s['host_stats'])
    other=(s['mode']=='digitalocean_live' and s['workers']==8 and s['scheduled']==800
           and s['clock_ok'] and s['max_clock_ms']<=8 and s['max_drift_ns']<=1000000
           and s['phase_median_ms']<=1 and s['phase_p95_ms']<=3 and s['mesh_connected']
           and c['attempt']==800 and c['published']==800
           and all(c.get(k,0)==0 for k in ('failed','clock_violation','drops')))
    if bool(other and strict)!=s['quality_ok']:
        raise ValueError("strict eligibility disagrees with original QC")
    return other
