"""Regenerate the manuscript tables and matched coverage audit after integrate.py."""
import sys,os,subprocess,runpy
from pathlib import Path
from integrate import *
import exp_atlas381_stage7_robustness_and_summary as stage7
import exp_alt_reference_models as alt

def refresh(root):
    tables={n:pd.read_parquet(U/('new_'+n+'.parquet')) for n in ['eligibility','spreading']}
    orig=read('atlas381_spreading')
    comp=pd.read_parquet(U/'completed_spreading.parquet')
    ext=co.external(read('atlas381_eligibility'),orig,comp,tables,U)
    co.stats(orig,comp,tables,ext,U)
    runpy.run_path(str(P/'experiments/atlas_expansion/summarize.py'))['refresh'](U)
    descriptor,_=stage7._compute_descriptor_stability_table(read('atlas381_observation_robustness'))
    write(descriptor,'atlas381_observation_robustness_descriptors')
    p=P/'experiments'
    sys.argv=['paper_tables.py',str(V),str(Q)]
    runpy.run_path(str(p/'atlas_expansion/paper_tables.py'))
    sys.path.insert(0,str(p/'atlas_coverage'))
    sys.argv=['summarize.py',str(L),str(L)]
    runpy.run_path(str(p/'atlas_coverage/summarize.py'))
    for name,src,base in [('propensity_results','classifications',L),('propensity_audit','ledger',L),('accuracy','accuracy',U)]:
        before=read(name,S)
        after=read(src,base)
        if name=='propensity_results':after=after[after.panel.isin(before.panel)]
        if name=='propensity_audit':
            after['rolling_weight']=1/after[after.rolling_conservative].groupby('family_id').network_id.transform('size')
            after.loc[~after.rolling_conservative,['rolling_mean','rolling_lo','rolling_hi','rolling_label','rolling_block_label']]=np.nan
        assert len(before)==len(after)
        write(after[before.columns],name,S)
    path=next(f.parent for f in root.glob('*/alt.csv'))
    for n,file,cols in [('exp1_alt_reference_models','alt',['ref_model','d_over_mu','p']),('multiplicity_spectrum_phase_diagram','phase',['r','p']),('same_vs_distinct_partner_contagion','partners',[])]:
        frame=splice(read(n),MANGAL,read(file,path).to_dict('records'),cols)
        if file=='alt':
            # Time-unit conversion for the separate 400,000-event reference blocks.
            frame.loc[frame.dataset_id.isin(SCALE),'mu']*=1000
        write(frame,n)
        if file=='alt':
            bench,dom=alt.build_benchmark_tables(frame)
            write(bench,'exp1_alt_reference_benchmarks')
            write(dom,'exp1_alt_reference_dominance')
    print("Refreshed current tables")

if __name__=='__main__':refresh(Path(sys.argv[1]).resolve())
