"""Draw the trial atlas from derived arrays and checks, without raw video."""
import json
import numpy as np
from matplotlib.backends.backend_pdf import PdfPages
from matplotlib import pyplot as plt
from matplotlib.patches import Circle
from scipy.ndimage import gaussian_filter1d

from figures import ink, green, slate, gold, grey, blue, label, colors
from summarize import ROOT, trace, read

OUT = ROOT / "cohort"
ARMS = ["PS", "RS", "PU", "RU"]
TITLES = ["Persistent · single", "Rotating · single", "Persistent · uncertain", "Rotating · uncertain"]


def draw_paths(pdf, runs, tour):
    f = plt.figure(figsize=(12, 16), facecolor="white")
    label(f, .064, .964, "TNC   /   ROBOTARIUM     •     STUDY A      /      01" if tour else
          "TNC   /   ROBOTARIUM     •     STUDY A      /      02", 10, green, True)
    label(f, .063, .933, "Beacon tours before navigation" if tour else "Navigation after the cue tours", 23, ink, True)
    label(f, .064, .908, "Two beacons visit six recipients in each trial. Each line traces a visible robot."
          if tour else "Color denotes recipient ID. Gray lines follow the two beacons. Dots mark the final estimated positions.", 11, slate)
    for j, title in enumerate(TITLES):
        label(f, .116+j*.214, .874, title, 10, ink, True)
    for i, seed in enumerate(range(910001, 910011)):
        y = .793-i*.078
        label(f, .042, y+.032, str(seed), 9, slate, True)
        for j, arm in enumerate(ARMS):
            row = runs[seed, arm]
            ax = f.add_axes([.108+j*.214, y, .203, .070])
            ax.set_facecolor("#f5f8fa")
            ax.set_xlim(-1.58,1.58)
            ax.set_ylim(-1.,1.)
            ax.set_aspect("equal")
            ax.set_xticks([])
            ax.set_yticks([])
            for sp in ax.spines.values():
                sp.set_color(grey)
            if not tour and row["complete"] == "False":
                ax.text(0, .09, "Recording ended", ha="center", fontsize=9, color=gold, weight="bold")
                ax.text(0,-.23, "before navigation", ha="center", fontsize=9, color=gold)
                continue
            with np.load(trace(OUT,row["run"])) as z:
                phase = z["information_phase"] == tour
                x = gaussian_filter1d(z["xy_m"][phase], 1.5, axis=0)
            if not tour:
                ax.add_patch(Circle((.95,0),.34,fill=False,color="#ccd9e0",lw=1,ls="--"))
            for k, c in enumerate(colors):
                ax.plot(*x[:,k].T, color=c, lw=.9 if k>1 else .65, alpha=.85)
                ax.plot(*x[-1,k], marker="o", ms=3, color=c)
            if tour and row["complete"] == "False":
                ax.text(0,-.93,"Partial recording",fontsize=7,ha="center",color=gold)
    label(f,.064,.051,"Coordinates in metres   /   Same arena scale in all panels   /   910001 is the camera development block",10,slate)
    label(f,.064,.032,"PS 910010 includes all six tours. Its recording stops during the wait before navigation.",10,gold)
    pdf.savefig(f)
    f.savefig(OUT / ("tour_paths.png" if tour else "navigation.png"), dpi=135)
    plt.close(f)


def accuracy(pdf, runs):
    doc=json.loads((OUT/"summary.json").read_text())
    rows=read(OUT/"endpoints.csv")
    f=plt.figure(figsize=(12,9.2),facecolor="white")
    label(f,.068,.948,"TNC   /   ROBOTARIUM     •     STUDY A      /      03",10,green,True)
    label(f,.067,.892,"How closely did the tracks match the logs?",22,ink,True)
    label(f,.068,.849,"The video and the controller share no clock. Final positions provide a check at one instant in each complete run.",11,slate)
    ax=f.add_axes([.10,.535,.84,.24])
    for i,key in enumerate(("uncorrected_error_mm","error_mm")):
        vals=np.sort([float(r[key]) for r in rows])
        ax.step(vals,np.arange(1,len(vals)+1)*100/len(vals),where="post",color=(gold,green)[i],
                label=("Camera map only","With heading correction")[i],lw=2)
    ax.set_xlabel("Distance from logged endpoint (mm)")
    ax.set_ylabel("Endpoints within distance (%)")
    ax.grid(color=grey, lw=.6)
    ax.legend(loc="lower right",frameon=False)
    label(f,.068,.436,"Arrival decisions for the six recipients",15,ink,True)
    label(f,.068,.398,"Each cell shows the count from video geometry and logged confidence, followed by the original hardware count.",10,slate)
    for i in range(10):
        label(f,.263+i*.067,.345,str(910001+i),8,slate,True)
    for j,arm in enumerate(ARMS):
        y=.295-j*.05
        label(f,.07,y,TITLES[j],10,ink,True)
        for i in range(10):
            row=runs[910001+i,arm]
            color=green if row["agreements"]=="6" else gold
            value=(row["video_arrivals"] or "–")+" / "+row["log_arrivals"]
            label(f,.271+i*.067,y,value,10,color,True)
    s=doc["complete"]
    label(f,.068,.077,f'{s["arrival_agreements"]} of {s["recipients"]} decisions agreed. Orange marks any disagreement or missing video endpoint.',10,slate)
    label(f,.068,.045,"This check uses logged confidence. The curves do not estimate position error over the entire path.",10,slate)
    pdf.savefig(f)
    f.savefig(OUT/"accuracy.png",dpi=135)
    plt.close(f)


if __name__=="__main__":
    runs={(int(r["seed"]),r["arm"]):r for r in read(OUT/"runs.csv")}
    with PdfPages(OUT/"atlas.pdf") as pdf:
        draw_paths(pdf,runs,True)
        draw_paths(pdf,runs,False)
        accuracy(pdf,runs)
