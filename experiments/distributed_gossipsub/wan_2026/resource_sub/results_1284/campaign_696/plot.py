"""Generate the comparison figure from comparisons.csv."""
import csv
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter
root=Path(__file__).parent
data=list(csv.DictReader((root/"comparisons.csv").open()))
keys=["local","transfer","delay","staggered"]
names=["Singapore guided","Amsterdam guided","Singapore delay-aware","Staggered"]
colors=["#006d64","#c25627","#514597","#697183"]
markers=["o","s","D","^"]
def lookup(f,k,p):
    return next(r for r in data if r["fleet"]==f and r["budget"]==str(k) and r["policy"]==p)
plt.rcParams.update({"font.size":10,"text.color":"#1b3044","axes.labelcolor":"#1b3044","axes.spines.right":False,"axes.spines.top":False,"axes.edgecolor":"#afbbc3","xtick.color":"#344d61","ytick.color":"#344d61","pdf.fonttype":42})
fig=plt.figure(figsize=(11.4,8.7))
gs=fig.add_gridspec(2,2,left=.09,right=.96,bottom=.135,top=.81,hspace=.56,wspace=.17,height_ratios=[1,.84])
fig.text(.055,.942,"GossipSub  /  Does local calibration improve delivery?",size=19,weight="bold")
fig.text(.055,.901,"Singapore network   ·   140 ms deadline   ·   Same receiver allocations for every schedule",size=11)
for j,f in enumerate(["F1","F3"]):
    ax=fig.add_subplot(gs[0,j])
    ax.set_title(("A    First" if j==0 else "B    Final")+" uninterrupted deployment",loc="left",size=11,pad=10,weight="bold")
    ax.grid(axis="y",color="#e1e8eb",linewidth=.7)
    ax.axhline(90,color="#78909c",linestyle=(0,(3,3)),lw=1)
    levels=[40,48,56,64,72,80]
    for i in [3,2,1,0]:
        ax.plot(levels,[float(lookup(f,k,keys[i])["mean_pct"]) for k in levels],color=colors[i],marker=markers[i],ms=5,lw=2.4 if i==0 else 1.6,label=names[i])
    ax.set_xticks(levels)
    ax.set_ylim(57,100)
    ax.set_yticks([60,70,80,90,100])
    ax.yaxis.set_major_formatter(PercentFormatter(100,decimals=0))
    ax.set_xlabel("Total admission slots per 20 ms")
    if j==0:ax.set_ylabel("Mean timely delivery")
handles,labels=ax.get_legend_handles_labels()
fig.legend(handles[::-1],labels[::-1],loc="center",bbox_to_anchor=(.51,.862),ncol=4,frameon=False)
ax=fig.add_subplot(gs[1,:])
ax.set_title("C    Singapore guided minus Amsterdam guided, averaged over all six budgets",loc="left",weight="bold",size=11,pad=9)
ax.set_xlim(-4.5,11.5)
ax.set_xticks(range(-4,12,2))
ax.grid(axis="x",color="#e1e8eb")
ax.axvline(0,color="#344d61",lw=1)
ax.spines["left"].set_visible(False)
ax.set_ylim(-.55,3.55)
for j,f in enumerate(["F1","F2a","F2b","F3"]):
    row=lookup(f,"average","transfer")
    v,l,h=[float(row[k]) for k in ["local_minus_policy_pp","lo95","hi95"]]
    color=colors[0] if j in (0,3) else colors[3]
    ax.errorbar(v,3-j,xerr=[[v-l],[h-v]],fmt="o",ms=7,lw=2,capsize=4,color=color)
    ax.text(h+.27,3-j,f"{v:+.2f}",va="center",color=color,weight="bold")
ax.set_yticks([3,2,1,0],["F1  (8)","F2a  (3)","F2b  (4)","F3  (8)"])
ax.set_xlabel("Difference in percentage points")
fig.text(.055,.049,"Intervals use 4,000 paired bootstrap resamples within each deployment. Parentheses give intact topology blocks.",size=9)
fig.text(.055,.025,"F2a and F2b are descriptive segments. One block spanned both sets of machines and is excluded. The dotted line marks 90%.",size=9)
fig.savefig(root/"SG696.png",dpi=175)
fig.savefig(root/"SG696.pdf")
