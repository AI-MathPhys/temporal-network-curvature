"""Independent archive checks. These use the compressed results and original logs."""
import json
import unittest
from pathlib import Path

import numpy as np
from scipy.spatial.distance import cdist

from contacts import episodes, match
from detect import sha
from summarize import read, trace
from track import layout

HERE=Path(__file__).resolve().parent
OUT=HERE/"cohort"


class FullStudy(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.runs=read(OUT/"runs.csv")
        cls.sources={s["run"]:s for s in read(OUT/"sources.csv")}
        cls.endpoints=read(OUT/"endpoints.csv")
        cls.stats=json.loads((OUT/"summary.json").read_text())

    def test_coverage(self):
        names={f"tnc_v13_{arm}_{seed}" for arm in ("ps","rs","pu","ru")
               for seed in range(910001,910011)}
        self.assertEqual(len(self.runs),40)
        self.assertEqual({r["run"] for r in self.runs},names)
        self.assertEqual(set(self.sources), names)
        self.assertEqual(len({s["video_sha256"] for s in self.sources.values()}),40)
        self.assertEqual(len(self.endpoints),39*8)
        self.assertEqual(self.stats["partial"],["tnc_v13_ps_910010"])
        self.assertEqual(self.stats["matched_blocks"],9)
        self.assertEqual(self.stats["frozen_camera"]["recordings"],35)
        self.assertEqual(len(read(OUT/"visits.csv")),1440)
        self.assertEqual(len(read(OUT/"path_comparisons.csv")),240)
        self.assertEqual(len(read(OUT/"sensitivity.csv")),360)

    def test_tracks(self):
        for r in self.runs:
            name=r["run"]
            with self.subTest(name=name):
                src=self.sources[name]
                path=trace(OUT,name)
                self.assertEqual(sha(path),r["trace_sha256"])
                log=HERE.parent/"returned"/name/"log.txt"
                self.assertEqual(sha(log),src["log_sha256"])
                if src["source"]=="repository":
                    self.assertEqual(sha(log.with_name("robotarium_video.mp4")),src["video_sha256"])
                with np.load(path,allow_pickle=False) as z:
                    raw,xy,t=z["raw_center_px"],z["xy_m"],z["nominal_s"]
                    self.assertTrue(np.isfinite(xy).all() and np.isfinite(raw).all())
                    self.assertEqual(xy.shape,(int(r["frames"]),8,2))
                    self.assertTrue((np.diff(z["frame"])==1).all())
                    self.assertLess(z["frame"][-1],int(src["frames"]))
                    np.testing.assert_allclose(z["frame"]/25,z["video_s"],atol=1e-5)
                    np.testing.assert_allclose(np.diff(t),.0396,atol=1e-6)
                    self.assertTrue(0<=t[0]<.04)
                    self.assertLess(np.linalg.norm(xy[0]-layout(int(r["seed"])),axis=1).max(),.10)
                    self.assertLess(2*float(r["max_step_px"]),float(r["min_spacing_px"]))
                    # Independently trace each detection back to its closest previous body.
                    for start in range(1,len(t),500):
                        end=min(start+500,len(t))
                        ds=raw[start:end,:,None]-raw[start-1:end-1,None,:]
                        self.assertTrue((np.sum(ds*ds,axis=3).argmin(axis=2)==np.arange(8)).all())
                    if name=="tnc_v13_ps_910010":
                        self.assertTrue(z["information_phase"].all())
                        self.assertEqual(z["frame"][-1],int(src["frames"])-1)
                        self.assertFalse(r["video_arrivals"])
                        self.assertFalse(r["agreements"])
                    else:
                        self.assertTrue(359.95<t[-1]<360)
                        self.assertFalse(z["information_phase"][-1])

    def test_geometry_and_events(self):
        errors=[]
        agreements=0
        for r in self.runs:
            n=r["run"]
            h=json.loads((HERE.parent/"returned"/n/"log.txt").read_text().splitlines()[-1])
            with np.load(trace(OUT,n)) as z:
                t,xy,mask=z["nominal_s"],z["xy_m"],z["information_phase"]
            events=episodes(t[mask],xy[mask])
            self.assertEqual(len(events),int(r["episodes"]))
            for tol,key in ((.5,"matched_05s"),(1.,"matched_1s")):
                self.assertEqual(len(match(events,h["encounters"],tol)),int(r[key]))
            self.assertLess(h["tour_completion_s"],t[-1])
            rows=[e for e in self.endpoints if e["run"]==n]
            if r["complete"]=="False":
                self.assertFalse(rows)
                continue
            logged=np.array(h["final_poses"])[:2].T
            end=xy[-1]
            distances=cdist(end,logged)
            self.assertTrue(np.array_equal(distances.argmin(0),np.arange(8)),n)
            self.assertTrue(np.array_equal(distances.argmin(1),np.arange(8)),n)
            errors.extend(distances.diagonal()*1000)
            np.testing.assert_allclose([float(x["error_mm"]) for x in rows], distances.diagonal()*1000)
            confident=np.zeros(8,bool)
            for cue in h["exchanges"]:
                confident[cue["receiver"]]=cue["confident"]
            θ=np.arange(8)*np.pi/4
            target=[.95,0]+.34*np.column_stack((np.cos(θ),np.sin(θ)))
            arrived=(np.linalg.norm(end-target,axis=1)<=.28)&confident
            self.assertEqual(int(r["video_arrivals"]),arrived[2:].sum())
            agreements+=np.sum(arrived[2:]==h["per_robot_arrived"][2:])
        self.assertEqual(agreements,self.stats["complete"]["arrival_agreements"])
        self.assertAlmostEqual(np.median(errors),self.stats["complete"]["endpoints_mm"]["median"])


if __name__=="__main__":
    unittest.main()
