"""Archived alternative layouts. Output is isolated from the manuscript and original figures."""
from pathlib import Path
from io import BytesIO
import subprocess,sys
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
import pandas as pd
import numpy as np
base=Path(__file__).resolve().parent
repo=base.parents[1]
root=repo/'data'
out=repo/'output'/'legacy'/'atlas_figures'
out.mkdir(exist_ok=True,parents=True)
def read(path,key):return pd.read_csv(path/(key+'.csv'),low_memory=False)
e=lambda k:read(root/'atlas_expansion',k)
c=lambda k:read(root/'atlas_consolidated',k)
w=lambda k:read(repo/'supplementary_data_1',k)
d=w('characterized_networks')
m=e('refit_residual_mechanisms')
d['key']=d.record_id.where(~d.network_id.str.endswith((':2011',':2012')) | ~d.network_id.str.contains('high-school-dynamic'),d.network_id)
d=d.merge(m[['dataset_id','delta_mc','delta_2hop']],left_on='key',right_on='dataset_id',how='left',validate='1:1')
assert d.delta_mc.notna().sum()==354
cl=c('clock_groups').set_index('group')
cl.loc['Neural']=[20,1534,.792,.718,.854]
cl=cl.loc[['Animals','Humans','Neural','Infrastructure_and_mobility','Physical_seismic_and_quantum','Automated_cyber_IoT_robotic']]
o=c('ordering')
v=e('refit_residual_cv_benchmark').iloc[:9]
p=c('propensity')
g=c('trajectory_grid')
st=c('adjusted_stability').set_index('condition')
fits=w('source_families').marginal_fit.value_counts().drop('insufficient_data')
assert fits.sum()==172
navy,teal,blue,amber,muted,violet='#183653','#00897f','#2672af','#cf6726','#53718b','#7951af'
pal=[teal,blue,amber,violet,'#c44776','#96812f','#58a1bf','#394d83','#75a841']
light='#e3ecf3'
mpl.rcParams.update({'font.size':7,'font.family':'DejaVu Sans','axes.labelcolor':navy,'text.color':navy,'axes.spines.top':False,'axes.spines.right':False,'axes.edgecolor':'#a3b6c5','axes.linewidth':.5,'xtick.color':muted,'ytick.color':muted,'xtick.major.size':2,'ytick.major.size':2,'xtick.major.pad':2,'ytick.major.pad':2,'xtick.labelsize':6.6,'ytick.labelsize':6.6,'pdf.fonttype':42,'legend.frameon':False,'lines.linewidth':1.35})
def page(height=460):
    global fig,H
    H=height
    fig=plt.figure(figsize=(482/72,H/72))
def axis(x,y,s,h):
    return fig.add_axes([x/482,1-(y+h)/H,s/482,h/H],facecolor='none')
def label(x,y,t,size=7,color=navy,bold=False,align='left'):
    fig.text(x/482,1-y/H,t,ha=align,va='center',fontsize=size,color=color,fontweight='bold' if bold else 'normal')
def panel(x,y,s,h,title):
    for dy,fc in [(h,'#f9fbfd'),(18,light)]:
        fig.add_artist(FancyBboxPatch((x/482,1-(y+dy)/H),s/482,dy/H,boxstyle="round,pad=0.001,rounding_size=0.009",transform=fig.transFigure,linewidth=.5,edgecolor='#cad9e4',facecolor=fc,zorder=-2))
    label(x+7,y+9,title,8.4,navy,True)
def old(name,x,y,b,h,total):
    # Crop before inclusion so superseded measurements are absent from the PDF.
    k=7
    raw=subprocess.check_output(['pdftoppm','-singlefile','-png','-scale-to-x',str(482*k),'-scale-to-y',str(total*k),'-x',str(x*k),'-y',str(y*k),'-W',str(b*k),'-H',str(h*k),str(base/'templates'/(name+'.pdf'))])
    ax=axis(x,y,b,h)
    ax.imshow(plt.imread(BytesIO(raw),format='png'),aspect='auto')
    ax.axis('off')
def finish(key):
    fig.savefig(out/('atlas_'+key+'.pdf'),metadata={'CreationDate':None})
    plt.close(fig)
def clocks(a):
    for j,(_,t) in enumerate(cl.iterrows()):
        a.errorbar(t['median'],5-j,xerr=[[t['median']-t.lo],[t.hi-t['median']]],fmt='o',color=pal[j],ms=3,capsize=2)
    a.set(yticks=range(6),yticklabels=['Cyber / IoT','Physical','Infrastructure','Neural','Human / market','Animals'],xlim=(.25,1.05),ylim=(-.6,5.6),xlabel='Individual Weibull shape')
    a.axvline(1,ls=':',color=muted,lw=.7)
def geom(a,values=None,title='',div=False,lim=None):
    a.set_title(title,loc='left',fontsize=8.2,pad=2,weight='bold')
    a.set_axis_off()
    if values is None:
        a.scatter(d.umap_x,d.umap_y,s=11,c=[pal[i-1] for i in d.region_k9],lw=.2,edgecolors='white')
        for i,t in d.groupby('region_k9'):
            a.text(t.umap_x.median(),t.umap_y.median(),str(i),fontsize=7,weight='bold',ha='center',va='center',bbox=dict(boxstyle='circle,pad=.16',fc='white',ec=pal[i-1],lw=.85))
    else:
        a.scatter(d.umap_x,d.umap_y,s=7,color='#d5dae0',lw=0)
        lim=lim or max(abs(values.min()),abs(values.max()))
        z=a.scatter(d.umap_x,d.umap_y,s=10,c=values,lw=0,cmap='RdBu_r' if div else 'viridis',vmin=-lim if div else None,vmax=lim if div else None)
        fig.colorbar(z,ax=a,shrink=.74,pad=.01,aspect=14)
def ordering(ax):
    x=np.arange(8)
    ax.bar(x,o.fam_order,width=.74,color=teal,label='Ordered')
    ax.bar(x,o.fam_cross,width=.74,bottom=o.fam_order,color=amber,label='Crossing')
    ax.bar(x,1-o.fam_order-o.fam_cross,width=.74,bottom=o.fam_order+o.fam_cross,color='#b8ccdb',label='Equal')
    ax.plot(x,o.fam_support,'o-',color=navy,ms=3,label='Supported')
    ax.set(xticks=x,xticklabels=o.D.astype(int),ylim=(0,1),xlabel=r'Horizon $D/\mu$',ylabel='Family share')
    ax.legend(loc='lower center',bbox_to_anchor=(.5,1.01),ncol=4,fontsize=6.2,columnspacing=.7,handlelength=1)
def response(a,sel):
    for i,y in c('responses').query('cohort==@sel').groupby('hits'):
        a.plot(y.p,y.positive,'o-',ms=2.8,color=pal[i-1],label='r = '+str(i))
    a.set(xlim=(-.02,.74),ylim=(-.04,1.04),xticks=[.02,.2,.5,.7],xticklabels=['.02','.2','.5','.7'],yticks=[0,.5,1])
def balanced(ax):
    b=g[g.has_all_8_horizons].groupby('D_over_mu').delta_mc.apply(lambda z:sum(z>0))
    x=np.arange(8)
    ax.plot(x,b/68,'-o',color=teal,ms=4)
    for i,k in enumerate(b):ax.text(i,k/68+.055,str(k),ha='center',fontsize=6.7,color=teal,weight='bold')
    ax.set(xticks=x,xticklabels=b.index.astype(int),xlabel=r'Horizon $D/\mu$',ylabel='Suppressed fraction',ylim=(0,1))
    ax.grid(axis='y',lw=.55,color='#bfd2df')
page(470)
old('fig1_temporal_atlas',0,361,482,109,470)
panel(4,4,222,148,'a   The Temporal Network Atlas')
panel(232,4,246,148,'b   Individual activity clocks')
panel(4,158,222,198,'c   Timing, propensity and stability')
panel(232,158,246,198,'d   A shared structural geometry')
for x,l,t in [(37,'5.82B','events'),(115,'387','networks'),(190,'10','domains')]:
    label(x,37,l,14,navy,True,'center');label(x,50,t,7,muted,False,'center')
for i,(k,n) in enumerate(d.domain.value_counts().items()):
    x=11+109*(i//5);y=70+i%5*16
    label(x,y,k.replace('Infrastructure & mobility','Infra. & mobility'),6.6)
    label(x+97,y,str(n),7.5,teal,True,'right')
clocks(axis(316,36,145,82))
for i,(k,n) in enumerate(fits.items()):
    y=192+i*16
    label(12,y,k.capitalize())
    q=axis(71,y-4,111,9)
    q.barh(0,1,color=light);q.barh(0,n/172,color=blue);q.set_xlim(0,1);q.axis('off')
    label(216,y,f'{100*n/172:.1f}%',7,navy,True,'right')
label(12,261,'Propensity classification',7.6,navy,True)
for j,(k,n) in enumerate(zip(['Product','Additive','Uncertain'],p.iloc[2,4:7])):
    label(12+70*j,275,k,7,muted)
    label(12+70*j,288,f'{n:.1%}',9,pal[j],True)
label(12,309,'Rank stability after duplicate clipping',7.5,navy,True)
for j,(k,n) in enumerate(zip(['Timing','Structure'],st.loc['op2_clip_2mu'])):
    label(12,325+16*j,k)
    q=axis(71,321+16*j,111,9);q.barh(0,1,color=light);q.barh(0,n,color=pal[1-j]);q.set_xlim(0,1);q.axis('off')
    label(216,325+16*j,f'{n:.3f}',7,navy,True,'right')
geom(axis(239,182,232,149))
label(355,344,'174 families   /   9 structural descriptors',7,muted,False,'center')
finish('overview')
page(454)
for box in [(0,0,482,110),(0,110,226,166),(286,276,196,178)]:
    old('fig2_curvature_principle',*box,454)
panel(229,113,249,160,'c   Ordering over eight horizons')
ordering(axis(263,156,201,78))
label(353,264,'354 networks in 154 families at ten mean intervals',6.9,muted,False,'center')
panel(4,278,279,172,'d   Local response by hit threshold')
for i,(sel,name) in enumerate([('all','All 354 networks'),('concentrated','272 concentrated')]):
    a=axis(37+131*i,337,101,69)
    response(a,sel)
    if not i:a.set_ylabel('Positive fraction')
    label(88+131*i,326,name,7.2,navy,True,'center')
a.legend(ncol=4,bbox_to_anchor=(-.27,1.28),loc='lower center',fontsize=6.5)
label(144,431,'Transmission probability',7,muted,False,'center')
finish('curvature')
page(473)
old('fig3_spreading_crossovers',0,0,482,157,473)
for i,title in enumerate(['c   Prediction across 154 families','d   Two-hop error and the causal frontier','e   Reversals over eight horizons','f   Five new source families']):
    panel(4+241*(i%2),161+156*(i//2),233,151,title)
a=axis(69,193,150,85)
for j,i in enumerate([1,2,3,4,5,6,8]):
    t=v.iloc[i];color=muted if i<4 else pal[i-4]
    a.errorbar(t.famw_r,6-j,xerr=[[t.famw_r-t.famw_r_ci_lo],[t.famw_r_ci_hi-t.famw_r]],fmt='s',ms=3,capsize=1.8,color=color)
a.set(yticks=range(7),yticklabels=['DMP','Midpoint','Cap-4','Two-hop','Regions','Structure','Timing'],xlim=(0,1.04),xlabel='Family-weighted Pearson r')
a.grid(axis='x',color=light)
a=axis(285,193,180,85)
a.axvline(3.3138357,color=navy,ls=':',lw=1)
for i,(_,t) in enumerate(sorted(m.groupby('learned_validity_regime'),key=lambda z:len(z[0].split('_')[1]))):
    a.scatter(t.mech_ho_frontier_max,abs(t.delta_mc-t.delta_2hop),s=6,lw=0,color=pal[i],alpha=.71,label=['Low gap','Saturation','Deep'][i])
a.set_xscale('symlog',linthresh=.1)
a.set(xticks=[0,.1,1,10,100],xticklabels=['0','.1','1','10','100'],xlabel='Maximum relative upper gap',ylabel='Absolute error')
a.legend(loc='upper left',fontsize=6.2,handletextpad=.1)
balanced(axis(42,349,178,80))
label(122,460,'68 networks   /   36 forward and 1 reverse',6.8,muted,False,'center')
a=axis(311,352,152,76)
new=e('accuracy').query("panel=='new_families'").set_index('predictor')
for i,k in enumerate(['delta_2hop','delta_cap4','delta_midpoint','delta_dmp']):
    q=new.loc[k]
    a.errorbar(q.family_mae,3-i,xerr=[[q.family_mae-q.mae_low],[q.mae_high-q.family_mae]],fmt='o',ms=4,color=pal[i],capsize=2)
a.set(yticks=range(4),yticklabels=['DMP','Midpoint','Cap-4','Two-hop'],xlabel='Mean absolute error',xlim=(0,.37),ylim=(-.5,3.5))
finish('prediction')
page(410)
fig.subplots_adjust(left=.115,right=.95,bottom=.11,top=.91,hspace=.66,wspace=.58)
axs=fig.subplots(2,2).ravel()
for a,t in zip(axs,['a   Observation operators','b   Marginal waiting times','c   Propensity by qualification','d   Individual clocks']):
    a.set_title(t,loc='left',fontsize=8.8,weight='bold',pad=10)
a=axs[0]
sel=st.loc[['op1_round_2mu','op2_clip_2mu','op3_union_2mu','thin_50pct','trunc_50pct']]
for j,(k,l) in enumerate([('I','Structure'),('F','Timing')]):
    a.barh(np.arange(5)-j*.33,sel[k],height=.33,color=pal[j],label=l)
a.set(yticks=np.arange(5)-.165,yticklabels=['Round','Clip','Union','Retain','Truncate'],xlabel='Median rank correlation',xlim=(0,1.02))
a.legend(loc='upper center',ncol=2,bbox_to_anchor=(.5,-.23))
axs[1].barh(fits.index,fits.values,color=blue)
axs[1].set(xlabel='Families',xlim=(0,105))
for i,n in enumerate(fits):axs[1].text(n+2,i,str(n),va='center')
a=axs[2]
left=0
for i,k in enumerate(['multiplicative','additive','inconclusive']):
    a.barh(range(4),p[k],left=left,height=.68,color=pal[i],label=['Product','Additive','Uncertain'][i])
    left+=p[k]
a.set(yticks=range(4),yticklabels=['Base','Strict','Larger','Strict +'],xlabel='Equal-family share',xlim=(0,1))
a.legend(ncol=3,fontsize=6.4,bbox_to_anchor=(.5,-.22),loc='upper center',columnspacing=.7,handlelength=1)
clocks(axs[3])
finish('descriptors')
page(440)
fig.subplots_adjust(left=.025,right=.97,top=.94,bottom=.035,hspace=.29,wspace=.1)
a=fig.subplots(3,3).ravel()
geom(a[0],title='a   Structural regions')
for ax,key,t in zip(a[1:],['descriptor_nodes','I5_tie_recurrence','I8_native_log_arity','I2_participation_entropy','I4_hub_dominance','I1_macro_modulation','I6_neighborhood_breadth','I7_partner_heterogeneity'],['b   Log₁₀ nodes','c   Tie recurrence','d   Log arity','e   Participation entropy','f   Hub dominance','g   Macro-modulation','h   Neighbourhood breadth','i   Partner heterogeneity']):
    geom(ax,np.log10(d[key]) if key=='descriptor_nodes' else d[key],t)
finish('structure')
page(420)
fig.subplots_adjust(left=.025,right=.97,top=.94,bottom=.035,hspace=.35,wspace=.14)
a=fig.subplots(3,2).ravel()
for ax,z,t,div in zip(a,[d.F2_iet_burstiness,d.degk_tb_mean.where(d.primary_propensity),d.delta_mc,d.delta_2hop,d.delta_mc-d.delta_2hop,d.F3_weibull_kappa],['a   Inter-event burstiness','b   Qualified propensity','c   Simulated shift','d   Two-hop shift','e   Signed error','f   Pooled Weibull shape'],[True,True,True,True,True,False]):
    geom(ax,z,t,div,max(abs(d.delta_mc).max(),abs(d.delta_2hop).max()) if ax in a[2:4] else None)
finish('dynamics')
page(384)
fig.subplots_adjust(left=.115,right=.96,top=.92,bottom=.14,hspace=.82,wspace=.47)
a=fig.subplots(2,2).ravel()
for ax,t in zip(a,['a   Ordered spectra','b   Simultaneous support','c   All 354 observations','d   272 concentrated observations']):
    ax.set_title(t,loc='left',weight='bold',fontsize=8.6,pad=9)
for ax,(raw,fam) in zip(a[:2],[('ordered','fam_order'),('supported','fam_support')]):
    for j,k in enumerate([raw,fam]):ax.plot(range(8),o[k],'-o',color=pal[j],ms=3,label=['Networks','Families'][j])
    ax.set(xticks=range(8),xticklabels=o.D.astype(int),ylim=(0,.85),xlabel=r'Horizon $D/\mu$',ylabel='Fraction')
    ax.legend(ncol=2,loc='upper center',fontsize=6.3)
for ax,l in zip(a[2:],['all','concentrated']):
    response(ax,l);ax.set(xlabel='Transmission probability',ylabel='Positive fraction')
a[2].legend(ncol=4,loc='upper center',bbox_to_anchor=(1.25,-.33))
finish('responses')
page(442)
fig.subplots_adjust(left=.12,right=.975,top=.94,bottom=.085,hspace=.66,wspace=.43)
a=fig.subplots(3,2).ravel()
for ax,t in zip(a,['a   Exact two-hop','b   Interval midpoint','c   Crossover classes','d   Balanced ladder','e   Forward detection','f   Certified directions']):
    ax.set_title(t,loc='left',fontsize=8.6,weight='bold',pad=6)
for ax,model in zip(a,['delta_2hop','delta_sandwich_mid']):
    ax.scatter(m.delta_mc,m[model],s=7,lw=0,alpha=.65,color=blue)
    lim=[min(m.delta_mc.min(),m[model].min()),max(m.delta_mc.max(),m[model].max())]
    ax.plot(lim,lim,lw=.8,color=navy,ls=':')
    ax.set(xlabel='Simulated log shift',ylabel='Predicted log shift')
counts=g.drop_duplicates('dataset_id').obs_regime.value_counts()
for i,k in enumerate(['supp_to_accel','persistent_supp','multiple_crossovers','persistent_accel','accel_to_supp']):
    a[2].barh(i,counts[k],color=teal)
    a[2].text(counts[k]+2,i,str(counts[k]),va='center')
a[2].set(yticks=range(5),yticklabels=['Reverse','Suppressed','Multiple','Accelerated','Forward'],xlim=(0,158),xlabel='Networks')
balanced(a[3])
det=c('crossing_detection')
for j,k in enumerate(['precision','recall']):
    a[4].barh(np.arange(3)-j*.32,det[k],height=.32,color=pal[j],label=k.capitalize())
a[4].set(yticks=np.arange(3)-.16,yticklabels=['Two-hop','Cap-4','DMP'],xlim=(0,1))
a[4].legend(ncol=2,bbox_to_anchor=(.5,-.12),loc='upper center')
lo=np.log(m.N2_exact_shuf/m.N_ub_tight_orig)
hi=np.log(m.N_ub_tight_shuf/m.N2_exact_orig)
assert np.allclose(.5*(lo+hi),m.delta_sandwich_mid)
idx=m.delta_sandwich_mid.argsort()
a[5].vlines(range(len(idx)),lo.iloc[idx],hi.iloc[idx],colors=np.where(m.certified_sign.iloc[idx]==0,'#b5cad9',amber),lw=.6)
a[5].axhline(0,lw=.6,color=navy);a[5].scatter(range(354),m.delta_mc.iloc[idx],s=2,lw=0,c=navy)
a[5].set(ylabel='Log shift',xlabel='Networks ordered by midpoint')
finish('spreading')
