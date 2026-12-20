"""Join the public timeout overlay and the independent propensity sensitivity."""
import pandas as pd
import numpy as np
from pathlib import Path

def integrate(base,net,elig):
    def read(name):
        return pd.read_csv(base/(name+'.csv'),low_memory=False,float_precision='round_trip')
    review=read('horizon_recovery').set_index('network_id')
    assert len(review)==23 and review.index.is_unique
    active=elig.unit.eq('Network')
    assert set(elig.loc[active & elig.horizon_reason.eq('timeout_during_ladder'),'network_id'])==set(review.index)
    assert review.four_horizons.all()
    for table in (net,elig):
        mask=table.network_id.isin(review.index)
        assert mask.sum()==23
        for c in ['four_horizons','eight_horizons']:
            table.loc[mask,c]=table.loc[mask,'network_id'].map(review[c]).to_numpy()
    for col,field in [('horizons_evaluated','after'),('evaluated_multiples','evaluated_multiples')]:
        m=elig.network_id.isin(review.index)
        elig.loc[m,col]=elig.loc[m,'network_id'].map(review[field]).to_numpy()
    elig.loc[m,'horizon_status']='evaluated'
    elig.loc[m,'horizon_reason']='ok'
    for name in ['four_horizons','eight_horizons']:
        z=net[net[name].eq(True)]
        net[name+'_weight']=1/z.groupby('family_id').network_id.transform('size')
    ledger=read('ledger')
    assert set(ledger.network_id)==set(net.network_id)
    audit=ledger[['network_id','family_id','primary_propensity','reason','rolling_conservative','rolling_reason',
                  'rolling_conservative_strict','single5_pass','single20_pass','rolling_test','rolling_eligible',
                  'rolling_coverage','rolling_timestamps','rolling_periods','rolling_pass','rolling_mean',
                  'rolling_lo','rolling_hi','rolling_label','rolling_block_label']].copy()
    audit['rolling_weight']=1/audit[audit.rolling_conservative].groupby('family_id').network_id.transform('size')
    audit.loc[~audit.rolling_conservative,['rolling_mean','rolling_lo','rolling_hi','rolling_label','rolling_block_label']]=np.nan
    labels=read('classifications')
    panels=['original','original_strict','rolling','rolling_strict','rolling_basic','added','hybrid','overlap_original',
            'overlap_rolling','original_no_wiki','rolling_no_wiki']
    labels=labels[labels.panel.isin(panels)].copy()
    labels=labels[['panel','uncertainty','n','families','multiplicative','additive','inconclusive','lo','hi',
                   'multiplicative_n','additive_n','inconclusive_n']]
    review=review.reset_index()
    hist=pd.read_csv(base.parent/'atlas381_horizon_ladder_curves.csv',low_memory=False)
    data=pd.concat([hist[hist.dataset_id.isin(review.dataset_id)],read('additional_curves')],ignore_index=True)
    tests=read('attempts')
    metrics=['delta_mc','delta_mc_se','delta_2hop','delta_cap4','delta_dmp','certified_sign']
    key=['dataset_id','D_over_mu']
    cells=tests.merge(data[key+metrics],on=key,how='left',validate='one_to_one')
    cells['network_id']=cells.dataset_id.map(review.set_index('dataset_id').network_id)
    assert cells.network_id.notna().all() and cells.delta_mc.notna().eq(cells.outcome.isin(['retained','evaluated'])).all()
    assert cells.groupby('network_id').delta_mc.count().eq(review.set_index('network_id').after).all()
    rec=review[['network_id','family_id','before','added','after','evaluated_multiples','eight_horizons','obs_regime','obs_Dstar',
                'block_mu','span_over_mu','event_budget','block_nodes','block_events']]
    cond=cells[['network_id','D_over_mu','outcome','detail',*metrics,'all_checks_pass','cert_outcome','n_windows_matched','mc_total_cascades']].copy()
    for k in ['certified_sign','n_windows_matched','mc_total_cascades']:cond[k]=cond[k].astype('Int64')
    cond['all_checks_pass']=cond.all_checks_pass.astype('boolean')
    counts=[]
    for label,frame in [('characterized',net),('primary_propensity',net[net.primary_propensity]),('rolling_propensity',audit[audit.rolling_conservative]),
                        ('spreading',net[net.spreading]),('multiplicity',net[net.multiplicity]),('four_horizons',net[net.four_horizons]),
                        ('eight_horizons',net[net.eight_horizons]),('robustness',net[net.robustness])]:
        counts.append((label,len(frame),frame.family_id.nunique(),'Network'))
    for k in ['marginal_waiting','individual_clock','coarsening']:
        counts.append((k,None,int((~active&elig[k].eq(True)).sum()),'Family'))
    cover=pd.DataFrame(counts,columns=['analysis','networks','families','unit'])
    cover['networks']=cover.networks.astype('Int64')
    return {'21_Analysis_Coverage':cover,'22_Propensity_Audit':audit,'23_Propensity_Results':labels,
            '24_Horizon_Recovery':rec,'25_Horizon_Settings':cond}

# Column definitions, with measurement units for estimates and counts.
FIELDS={
'analysis':'Analysis name. Primary and rolling propensity use different eligibility rules.',
'unit':'Unit that qualifies. Family analyses can include three timing sources outside the characterized networks.',
'networks':'Number of eligible networks. Blank for family analyses.',
'families':'Number of represented source families.',
'network_id':'Stable observation key from sheet 04.',
'family_id':'Source family used for weighting.',
'primary_propensity':'Passes the original propensity rule. Filter false to inspect the 210 original exclusions.',
'reason':'Original qualification or failure. Joined terms identify every missed threshold.',
'rolling_conservative':'Passes pooled thresholds and has at least ten scored times in each of at least two periods.',
'rolling_reason':'First unavailable prerequisite or all missed rolling thresholds. Periods refers to the two-period rule.',
'rolling_conservative_strict':'Repeated support plus 2% coverage, 100 eligible events and 50 scored times.',
'single5_pass':'Single chronological 60/20/20 split with up to 5,000 candidate groups. Original thresholds.',
'single20_pass':'Same split and thresholds with up to 20,000 candidate groups.',
'rolling_test':'Total test events in five disjoint periods. Periods without qualifying groups still count.',
'rolling_eligible':'Test events whose groups have fitted competitors of the same size.',
'rolling_coverage':'Eligible events divided by all test events. Blank when the denominator is zero.',
'rolling_timestamps':'Distinct scored test timestamps across all five periods.',
'rolling_periods':'Number of periods with at least ten scored timestamps.',
'rolling_pass':'Pooled support of at least 0.5% coverage, 50 eligible events and 20 distinct scored times.',
'rolling_mean':'Mean timestamp log score difference, multiplicative minus additive. Only repeated-support estimates are shown.',
'rolling_lo':'Lower endpoint of the 95% timestamp bootstrap interval on the score difference.',
'rolling_hi':'Upper endpoint of the 95% timestamp bootstrap interval on the score difference.',
'rolling_label':'Classification from the timestamp bootstrap. A positive lower limit favors multiplication.',
'rolling_block_label':'Classification with contiguous block resampling to assess temporal dependence.',
'rolling_weight':'Reciprocal of the number of eligible networks in this family under the repeated-support rule.',
'panel':'Original is primary. Rolling requires repeated support. Basic pools only. Added contains new qualifiers. Hybrid retains original labels. Overlap uses shared networks. No wiki omits Wikimedia.',
'uncertainty':'Resampling unit used to classify each observation. Block resamples up to 20 chronological chunks.',
'n':'Number of classified networks, including inconclusive classifications.',
'lo':'Lower endpoint of the 95% family bootstrap interval for the multiplicative share.',
'hi':'Upper endpoint of the 95% family bootstrap interval for the multiplicative share.',
'before':'Horizon settings retained from the original partial calculation.',
'added':'Additional horizon settings evaluated after the original calculation timed out.',
'after':'Total evaluated settings after recovery. Four or more define the trajectory cohort.',
'evaluated_multiples':'Evaluated values of D divided by the mean positive node gap, in increasing order.',
'eight_horizons':'All eight horizon settings are available.',
'obs_regime':'Observed trajectory classification from the original crossing rule.',
'obs_Dstar':'First estimated crossing according to the original rule. Blank when absent.',
'block_mu':'Mean positive node gap in the trajectory block. Units follow the source clock on sheet 04.',
'span_over_mu':'Observation span divided by the mean positive node gap.',
'event_budget':'Maximum events in the original trajectory block.',
'block_nodes':'Nodes in the selected block.',
'block_events':'Events retained in the selected block.',
'D_over_mu':'Horizon duration divided by the mean positive node gap. Transmission probability is 0.2.',
'outcome':'Retained measurements are original. Evaluated measurements are new. Other settings lack span or matched windows.',
'detail':'Reason for the setting outcome. The span threshold is 1.02 times the horizon.',
'delta_mc':'Natural log of shuffled mean reach divided by native mean reach in strict-time simulation.',
'delta_mc_se':'Monte Carlo standard error of the log contrast.',
'delta_2hop':'Log reach contrast from exact two-hop propagation.',
'delta_cap4':'Log reach contrast from the capped finite-size prediction.',
'delta_dmp':'Log reach contrast from temporal dynamic message passing.',
'certified_sign':'Guaranteed direction. Positive indicates suppression, negative acceleration, zero uncertified.',
'all_checks_pass':'All numerical checks passed for the evaluated setting.',
'cert_outcome':'Comparison between certified direction and measured sign.',
'n_windows_matched':'Matched windows used in a newly evaluated setting.',
'mc_total_cascades':'Total native and shuffled simulated cascades in a newly evaluated setting.'}
for label in ['multiplicative','additive','inconclusive']:
    FIELDS[label]='Family-weighted share classified as '+label+'. Each represented family has total weight one.'
    FIELDS[label+'_n']='Unweighted network count classified as '+label+'.'

def describe(tables,columns):
    rows=[]
    for name,z in tables.items():
        for col,values in z.items():
            k=values.dtype.kind
            typ={'b':'Flag','i':'Integer','f':'Number'}.get(k,'Text')
            unit={'Text':'Label or key','Integer':'Count','Flag':'Not applicable','Number':'Dimensionless'}[typ]
            if col in ['rolling_mean','rolling_hi','rolling_lo'] or col.startswith('delta_'):unit='Natural log units'
            if col in ['rolling_weight','rolling_coverage','lo','hi','multiplicative','additive','inconclusive']:unit='Fraction'
            if col in ['D_over_mu','obs_Dstar','span_over_mu']:unit='Mean gaps'
            if col=='block_mu':unit='Source time units'
            if col=='certified_sign':unit='Direction'
            rows.append([name,col,FIELDS[col],typ,unit,'False | True' if typ=='Flag' else typ,
                         'Unavailable or inapplicable','','B2–B4' if name[:2] in ('22','23') else 'Horizon and coverage audit'])
    return pd.DataFrame(rows,columns=columns)
