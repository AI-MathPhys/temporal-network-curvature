"""Check scene geometry at a fixed offset before video end. Does not establish robot IDs."""
import sys
from pathlib import Path
import cv2 as cv
import numpy as np
from scipy.spatial.distance import cdist, pdist
from scipy.optimize import linear_sum_assignment
from analyze import out, read, sha, csv_out, json

pipeline=out.parent/"trajectory_reconstruction"
sys.path.insert(0,str(pipeline))
from geometry import basis
from track import glare

weights=np.array(read(pipeline/"results/calibration.json")["weights"])
records=[]
for run in sorted(["tnc_v13_ps_910009","tnc_v13_pu_910003","tnc_v13_pu_910008","tnc_v13_rs_910006","tnc_v13_ru_910003"]):
    f=out.parent/"returned"/run/"robotarium_video.mp4"
    assert sha(f)==read(out.parent/"publication_checksums.json")[f.relative_to(out.parent).as_posix()]
    log=json.loads((f.parent/"log.txt").read_text().splitlines()[-1])
    pose=np.array(log["final_poses"])
    expected=pose[:2].T+.03*np.stack((np.cos(pose[2]),np.sin(pose[2])),axis=1)
    cap=cv.VideoCapture(str(f))
    assert tuple(cap.get(i) for i in (3,4,5))==(1920,1080,25)
    n=int(cap.get(cv.CAP_PROP_FRAME_COUNT))
    # First four pilot recordings ended 4.48 to 4.60 s after the inferred deadline.
    cap.set(cv.CAP_PROP_POS_FRAMES,n-125)
    observations=[]
    for k in range(26):
        ok,frame=cap.read()
        assert ok
        if k not in [0,12,25]:continue
        mask=cv.threshold(cv.cvtColor(frame,cv.COLOR_BGR2GRAY),75,255,cv.THRESH_BINARY_INV)[1]
        closed=cv.morphologyEx(mask,cv.MORPH_CLOSE,np.ones((7,7),np.uint8))
        centers=[]
        for c in cv.findContours(closed,cv.RETR_EXTERNAL,cv.CHAIN_APPROX_SIMPLE)[0]:
            center,(w,h),_=cv.minAreaRect(c)
            a=cv.contourArea(c)
            if 1150<a<5700 and 32<min(w,h) and max(w,h)<100 and a/(w*h)>.45:
                centers.append(center)
        if len(centers)!=8:centers=glare(frame)
        assert len(centers)==8,(f,len(centers))
        mapped=basis(np.array(centers))@weights[:16].reshape(2,-1).T
        idx=linear_sum_assignment(cdist(expected,mapped))[1]
        observations.append(mapped[idx])
    cap.release()
    discrepancy=np.linalg.norm(observations[1]-expected,axis=1)
    rec=dict(run=f.parent.name,sha256=sha(f),duration_s=n/25,median_discrepancy_mm=round(float(np.median(discrepancy))*1000,2),
             max_discrepancy_mm=round(discrepancy.max().item()*1000,2),min_center_distance_m=round(pdist(observations[1]).min().item(),4),
             max_shift_over_second_mm=round(np.linalg.norm(observations[-1]-observations[0],axis=1).max().item()*1000,2))
    records.append(rec)
    print(rec)
csv_out("video_spot_checks.csv",records)
