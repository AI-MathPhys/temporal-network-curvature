"""Reduce the private results to public, non-identifying network summaries."""
import argparse
from horizons import D,ID,read,targets,h,root,Path,pd,np,json
from support import cohort

def save(frame,folder,name):
    frame.to_csv(folder/(name+'.csv'),index=False,lineterminator='\n')
    frame.to_parquet(folder/(name+'.parquet'),index=False)

def main(work,out,preview=False):
    out.mkdir(exist_ok=True,parents=True)
    baseline=targets()
    old=read('horizon_ladder_curves')
    net=cohort()
    assert set(baseline.index)<=set(net.index)
    folders={json.loads(p.read_text())[ID]:p.parent for p in work.glob('*/meta.json')}
    assert set(folders)==set(baseline.index)
    attempts=[];updated=[];extra=[];overview=[]
    for key,original in baseline.sort_index().iterrows():
        folder=folders[key]
        m=json.loads((folder/'meta.json').read_text())
        existing=old.loc[old[ID]==key]
        assert set(m['known'])==set(existing.D_over_mu) and len(existing)==original.n_horizons_evaluated
        meta={ID:key,**original.loc['canonical_family_id':'seed'].to_dict()}
        assert meta['canonical_family_id']==net.at[key,'family_id']
        rows=existing.to_dict('records')
        gaps=[]
        for value in h.HORIZON_LADDER:
            d=int(value)
            done=folder/f'd{d}.json'
            if d in m['known']:
                assert not done.exists()
                result=existing[existing.D_over_mu.eq(d)].iloc[0].to_dict()
                status,reason='retained','original_measurement'
            elif m['span']<d*m['mu']*1.02:
                status,reason,result='insufficient_span','span_below_1.02D',{}
            elif done.exists():
                result=json.loads(done.read_bytes())
                status,reason=result['status'],result['reason']
                assert status in ('evaluated','statistically_ineligible')
                if status=='evaluated':
                    assert result['D_over_mu']==value and result['p']==h.P_PRIMARY
                    assert result['n_shuf_reps']==3 and 4<=result['n_windows_matched']<=20
                    assert result['n_pairs_per_rep']==6*result['n_windows_matched']
                    row={**meta,'event_budget_used':m['budget'],'block_nodes':m['n'],'block_events':m['events']}
                    row.update({k:result[k] for k in old.columns if k not in row})
                    rows.append(row)
                    extra.append(row)
                else:gaps.append(str(d))
            elif preview:
                result,status,reason={},'pending','pending'
            else:raise RuntimeError((key,d,'missing result'))
            attempts.append({ID:key,'D_over_mu':d,'outcome':status,'detail':reason,
                             **{col:result.get(col) for col in ['n_windows_matched','n_pairs_per_rep','n_shuf_reps',
                              'mc_draws_orig_per_pair','mc_draws_shuf_per_pair','mc_total_cascades','all_checks_pass','cert_outcome']},
                             **{k:v for k,v in result.items() if k.startswith('check_')}})
        rows.sort(key=lambda r:r['D_over_mu'])
        result,_=h.summarize_ladder(meta,m['budget'],rows)
        assert len(rows)==result['n_horizons_evaluated']
        updated.append(result)
        overview.append(dict(dataset_id=key,network_id=net.at[key,'network_id'],family_id=net.at[key,'family_id'],
            before=len(existing),added=len(rows)-len(existing),after=len(rows),four_horizons=len(rows)>=4,eight_horizons=len(rows)==8,
            evaluated_multiples=', '.join(str(int(r['D_over_mu'])) for r in rows),unmatched=', '.join(gaps) or None,
            obs_regime=result['obs_regime'],obs_Dstar=result.get('obs_Dstar'),block_mu=m['mu'],span_over_mu=m['span']/m['mu'],
            event_budget=m['budget'],block_nodes=m['n'],block_events=m['events'],block_sha256=m['sha256']))
    z=pd.DataFrame(extra,columns=old.columns)
    assert not pd.concat([old,z]).duplicated([ID,'D_over_mu']).any()
    for name,col in [('mc','N_mc'),('cap4','N_cap4'),('2hop','N2_exact'),('dmp','N_dmp')]:
        assert np.allclose(z['delta_'+name],np.log(z[col+'_shuf']/z[col+'_orig']),rtol=1e-12,atol=1e-12)
    assert np.allclose(z.delta_mc_se,np.hypot(z.N_mc_se_orig/z.N_mc_orig,z.N_mc_se_shuf/z.N_mc_shuf))
    assert ((z.N2_exact_shuf>z.N_ub_tight_orig).astype(int)-(z.N2_exact_orig>z.N_ub_tight_shuf).astype(int)==z.certified_sign).all()
    table=pd.DataFrame(attempts)
    assert len(table)==184
    print(table.outcome.value_counts(),z.all_checks_pass.value_counts(),z.cert_outcome.value_counts(),sep='\n')
    overview=pd.DataFrame(overview)
    print(overview[['before','added','after','four_horizons','eight_horizons']].sum())
    for col in table.filter(regex='^n_|^mc_'):table[col]=table[col].astype('Int64')
    for col in table.filter(regex='^check_|all_checks_pass'):table[col]=table[col].astype('boolean')
    save(table,out,'attempts')
    save(overview,out,'horizon_recovery')
    save(z,out,'additional_curves')
    save(pd.DataFrame(updated,columns=read('crossovers').columns),out,'recovered_crossovers')
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('work',type=Path);parser.add_argument('out',type=Path)
    parser.add_argument('--preview',action='store_true')
    args=parser.parse_args()
    if args.preview and root in args.out.resolve().parents:raise ValueError('Use private scratch for previews')
    main(args.work,args.out,args.preview)
