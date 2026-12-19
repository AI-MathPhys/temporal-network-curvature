"""Publication plots sourced solely from reviewed aggregate tables."""
from pathlib import Path
import sys
import pandas as pd
import numpy as np
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter
from matplotlib.lines import Line2D
navy,teal,rust,light,grey="#163149","#087B74","#B8482A","#DBE5EA","#5A6F7C"
mpl.rcParams.update({"font.size":9,"font.family":"DejaVu Sans","pdf.fonttype":42,"svg.fonttype":"none",
    "axes.spines.top":False,"axes.spines.right":False,"axes.spines.left":False,"axes.edgecolor":light,
    "axes.labelcolor":navy,"axes.titlecolor":navy,"axes.titleweight":"bold","xtick.color":grey,"ytick.color":grey,
    "ytick.major.size":0,"text.color":navy,"legend.frameon":False,"legend.fontsize":8})
base=Path(sys.argv[1])
folder=base/"figures"
folder.mkdir(exist_ok=True)
def get(name):
    return pd.read_parquet(base/(name+".parquet"))
def finish(fig,name):
    for suffix in (".pdf",".png"):
        fig.savefig(folder/(name+suffix),bbox_inches="tight",dpi=270,pad_inches=.16)
    plt.close(fig)
def title(ax,t):
    ax.set_title(t,loc="left",pad=13,fontsize=11)
def grid(ax,axis="y"):
    ax.set_axisbelow(True)
    ax.grid(axis=axis,color=light,lw=.65)
def header(fig,headline,sub):
    fig.text(.02,.978,headline,va="top",weight="bold",fontsize=15)
    fig.text(.02,.92,sub,va="top",color=grey,fontsize=9)

names={"alibaba":"Alibaba calls","google":"Google schedules","nasdaq":"Nasdaq orders","ripe":"RIPE updates",
    "mawi":"MAWI packets","mawi_flow":"MAWI flows","school2011":"School 2011","school2012":"School 2012","mooc":"MOOC"}
cohort=get("new_spreading").query("is_primary").set_index("stream")
fig,aa=plt.subplots(1,2,figsize=(10,4.8),gridspec_kw={"width_ratios":[1.3,1]})
fig.subplots_adjust(top=.73,bottom=.22,left=.145,right=.98,wspace=.53)
header(fig,"How event order changes simulated reach","Positive shifts mean that shuffling timestamps increases mean reach. Error bars show one simulation standard error.")
for j,(d,t) in enumerate([(cohort.loc[list(names)[:6]],"a    Expansion observations"),(get("recovered").query("is_primary").sort_values("delta_mc"),"b    Recovered observations")]):
    ax=aa[j]
    title(ax,t)
    grid(ax,"x")
    y=np.arange(len(d))[::-1]
    ax.axvline(0,lw=1,color=navy,zorder=1)
    ax.errorbar(d.delta_mc,y,xerr=d.delta_mc_se,fmt="o",color=navy,ms=5,capsize=2,lw=1,label="Strict SI simulation")
    ax.scatter(d.delta_2hop,y-.18,marker="s",color=rust,s=18,label="Two-hop prediction")
    ax.scatter(d.delta_dmp,y+.18,marker="D",color=teal,s=18,label="Temporal DMP")
    labels=[names[n] for n in d.index] if j==0 else [v.split(":")[1].replace("-"," ").title().replace("Somar","SOMAR").replace("Gccel","GCCEL").replace("Ehb","EHB") for v in d.dataset_id]
    labels=[v.replace("Github","GitHub").replace("Sap Salt Erp","SAP SALT ERP").replace("Retail Ii","Retail II") for v in labels]
    ax.set_yticks(y,labels)
    ax.set_ylim(-.65,len(d)-.35)
    ax.set_xlabel("Log reach ratio (shuffled / original)")
fig.legend(*aa[0].get_legend_handles_labels(),loc="lower left",bbox_to_anchor=(.01,.038),ncol=3)
fig.text(.02,.006,"MAWI views share a capture. Only packets enter the primary comparison. All panels use a horizon of 10 mean gaps and transmission probability 0.20.",fontsize=8,color=grey)
finish(fig,"reach")
fig,aa=plt.subplots(1,2,figsize=(10,4.65))
fig.subplots_adjust(top=.71,bottom=.21,left=.09,right=.98,wspace=.31)
header(fig,"Observation geometry and propagation","The embedding is refitted on the corrected cohort. Simulations use only the eligible portion of each horizon ladder.")
a,b=aa
title(a,"a    Structural projection")
geo=get("refit_geometry")
e=get("new_eligibility").set_index("dataset_id")
for i,d in geo.groupby("leiden_k9"):
    a.scatter(d.refit_x,d.refit_y,s=14,lw=0,alpha=.65,color=plt.cm.tab10(i-1))
z=geo[geo.dataset_id.isin(e.query("panel=='new'").index)]
a.scatter(z.refit_x,z.refit_y,s=60,facecolors="none",edgecolors=navy,lw=1.25)
a.set(xticks=[],yticks=[],xlabel="UMAP 1",ylabel="UMAP 2")
a.spines["bottom"].set_visible(False)
title(b,"b    Sensitivity to propagation horizon")
grid(b)
b.axhline(0,color=navy,lw=.8)
curves=get("new_horizon_ladder_curves")
for (s,c) in zip(list(names)[:6],[teal,rust,"#625999","#407AB8",navy,grey]):
    q=curves[curves.stream==s].sort_values("D_over_mu")
    b.plot(q.D_over_mu,q.delta_mc,"o-" if s!="mawi_flow" else "o--",ms=3,lw=1.4,label=names[s],color=c)
b.set_xscale("log")
b.set_xticks([1,2,5,10,20,50,100,200],["1","2","5","10","20","50","100","200"])
b.set_xlabel("Horizon / mean gap")
b.set_ylabel("Log reach ratio")
b.legend(loc="upper center",bbox_to_anchor=(.5,-.19),ncol=3,fontsize=7.4,handlelength=1.4,columnspacing=1)
a.text(0,-.2,"Colour indicates a Leiden consensus region.\nRings mark new families. Axes are dimensionless.",transform=a.transAxes,color=grey,fontsize=8)
finish(fig,"geometry")
fig,aa=plt.subplots(1,2,figsize=(10,4.9))
fig.subplots_adjust(top=.73,bottom=.2,left=.09,right=.98,wspace=.31)
header(fig,"Independent measurements in two systems","These descriptive associations have different denominators. Neither panel measures a simulated cascade.")
a,b=aa
title(a,"a    Urban fibre link")
q=get("quantum_fidelity")
for col,err,label,color in [("without_background","reported_error_without","Without background",teal),("with_background","reported_error_with","With background",rust)]:
    a.errorbar(q.drift_seconds,q[col],yerr=q[err],color=color,marker="o",ms=4,capsize=3,label=label)
a.set(xlabel="Drift duration (seconds)",ylabel="Reported fidelity (%)",ylim=(90,100))
grid(a)
a.legend(loc="center left")
title(b,"b    Google task schedules")
z=get("audit_google_load")
labels=["1","2–3","4–7","8–15","16–31","32–63"]
b.bar(np.arange(len(z)),z.finish_fraction,color=[teal]*4+[grey]*2,width=.7)
b.set_xticks(np.arange(len(z)),labels)
b.yaxis.set_major_formatter(PercentFormatter(1))
b.set(xlabel="Starts per machine-minute",ylabel="Finish share among matched ends",ylim=(0,.55))
grid(b)
fig.text(.02,.035,"Fidelity bars use the supplied uncertainties. Google bins have different workload mixes. The final two bins contain 2,189 and 12 machine-minutes.",fontsize=8,color=grey)
finish(fig,"measured")
