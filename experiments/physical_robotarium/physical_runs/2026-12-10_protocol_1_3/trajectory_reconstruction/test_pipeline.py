"""Unit checks and independent consistency checks for the four returned trials."""

import csv
import json
import unittest
from pathlib import Path

import numpy as np

from contacts import episodes, match
from track import layout


def getrows(name):
    with Path("results", name + ".csv").open() as f:
        return list(csv.DictReader(f))


class Detector(unittest.TestCase):
    def trace(self, x):
        arr = np.zeros((len(x), 8, 2))
        arr[:, :, 0] = np.arange(8) * 3
        arr[:, 1, 0] = x
        return episodes(np.arange(len(x)) * 0.04, arr)

    def test_dwell(self):
        self.assertFalse(self.trace([0.4] * 8 + [0.47] + [0.46] * 8))
        self.assertEqual(len(self.trace([0.46] * 9)), 1)
        self.assertEqual(len(self.trace([0.46] * 9 + [0.53] + [0.4] * 9)), 1)
        self.assertEqual(len(self.trace([0.46] * 9 + [0.54] + [0.4] * 9)), 2)

    def test_one_to_one(self):
        a = self.trace([0.4] * 9)
        self.assertEqual(len(match(a, a + a)), 1)
        self.assertFalse(match(a, [dict(a[0], j=3)]))
        self.assertFalse(match(a, [dict(a[0], time_s=1.4)]))
        self.assertFalse(match([], a))


class Pilot(unittest.TestCase):
    def test_tracks(self):
        doc = json.loads(Path("results/summary.json").read_text())
        self.assertEqual(len(doc["runs"]), 4)
        errors = []
        for r in doc["runs"]:
            n = r["run"]
            z = np.load("results/" + n + ".npz")
            ts = z["nominal_s"]
            a = z["xy_m"]
            self.assertLess(ts[0], 0.04)
            self.assertTrue(359.95 < ts[-1] < 360.0)
            self.assertTrue(np.all(np.diff(z["frame"]) == 1))
            self.assertTrue(np.isfinite(a).all())
            self.assertTrue(np.allclose(np.diff(z["video_s"]), 0.04))
            self.assertEqual(a.shape, (len(ts), 8, 2))
            self.assertTrue(
                np.max(np.linalg.norm(a[0] - layout(doc["seed"]), axis=1)) < 0.10
            )
            raw = z["raw_center_px"]
            self.assertTrue(r["max_step_px"] * 2 < r["min_raw_separation_px"])
            e = [x for x in getrows("endpoints") if x["run"] == n]
            target = np.array([[float(x["log_x_m"]), float(x["log_y_m"])] for x in e])
            # Check IDs backwards with an independent nearest-neighbor pass.
            ids = np.linalg.norm(target[:, None] - a[-1], axis=-1).argmin(axis=1)
            np.testing.assert_array_equal(ids, np.arange(8))
            back = np.linalg.norm(raw[1:, :, None] - raw[:-1, None, :], axis=-1).argmin(
                axis=2
            )
            self.assertTrue((back == np.arange(8)).all())
            errors.extend(np.linalg.norm(a[-1] - target, axis=1) * 1000)
            self.assertEqual(r["video_in_target_ids"], r["logged_arrival_ids"])
            self.assertEqual(r["geometry_agreements"], 6)
            self.assertEqual(r["arrival_agreements"], 6)
        self.assertAlmostEqual(np.median(errors), doc["endpoint_mm"]["median"])

    def test_events(self):
        self.assertEqual(len(getrows("misses")), 0)
        events = getrows("episodes")
        self.assertEqual(len(events), 152)
        self.assertEqual(len({(e["run"], e["log_index"]) for e in events}), 152)
        self.assertLess(max(abs(float(e["timing_difference_s"])) for e in events), 0.5)
        self.assertTrue(
            all(
                int(e["matches"]) == int(e["video"]) == int(e["log"]) == 38
                for e in getrows("sensitivity")
                if e["tolerance_s"] == "1.0"
            )
        )
        visits = getrows("visits")
        self.assertEqual(len(visits), 144)
        self.assertTrue(
            all(
                float(v["duration_s"]) >= 0.30 and float(v["max_m"]) <= 0.46
                for v in visits
            )
        )
        self.assertEqual(sum(v["logged_virtual_cue"] == "True" for v in visits), 48)
        for n in {e["run"] for e in events}:
            edges = [
                r
                for r in getrows("edges")
                if r["run"] == n and int(r["video_episodes"])
            ]
            self.assertEqual(
                sorted(int(r["video_episodes"]) for r in edges), [6, 6, 6, 6, 7, 7]
            )
            self.assertEqual(
                sorted(int(r["logged_cues"]) for r in edges),
                [0, 0, 0, 0, 6, 6] if n.split("_")[2].startswith("p") else [2] * 6,
            )


if __name__ == "__main__":
    unittest.main()
