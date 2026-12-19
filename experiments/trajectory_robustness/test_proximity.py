"""Small synthetic tests for the optional trajectory extension."""

import unittest

import numpy as np
import pandas as pd
from proximity import cartesian, extract, positions


def synthetic(distance, altitude=0, omit=()):
    t = np.repeat(np.arange(len(distance)) * 5, 2)
    ids = np.tile([0, 1], len(distance))
    h = np.where(ids == 1, altitude, 0)
    xyz = np.zeros((len(t), 3))
    xyz[1::2, 0] = distance
    valid = ~((ids == 1) & np.isin(t, omit))
    fresh = {k: np.ones(valid.sum(), dtype=bool) for k in (0, 1, 3)}
    events = extract(t[valid], ids[valid], xyz[valid], h[valid], fresh, [0, 1], {})
    return events[events.view == "primary"]


class TestProximity(unittest.TestCase):
    def test_dateline_and_feet(self):
        xyz = cartesian(
            np.zeros(3), np.array([179.99, -179.99, 179.99]), np.array([0, 0, 1000])
        )
        self.assertAlmostEqual(np.linalg.norm(xyz[0] - xyz[1]), 2223.9, places=1)
        self.assertAlmostEqual(np.linalg.norm(xyz[0] - xyz[2]), 304.8)

    def test_duration_altitude_and_separation(self):
        # At 10 s cadence, the far readings at 50 and 60 s close the bout at 50.
        d = [35000] * 2 + [24000] * 8 + [35000] * 3
        row = synthetic(d, 2000).iloc[0]
        self.assertEqual((row.start, row.confirmed, row.stop), (10, 40, 50))
        self.assertFalse(row.left or row.right)
        self.assertTrue(synthetic(d, 2001).empty)
        self.assertTrue(synthetic(d[:8]).empty)

    def test_missing_intermediate_time(self):
        # Missing at 25 s splits the four near samples on the ten-second grid.
        d = [35000] * 2 + [24000] * 8 + [35000] * 3
        self.assertTrue(synthetic(d, omit=[25]).empty)
        self.assertTrue(synthetic([24000] * 10).iloc[0].left)

    def test_freshness_and_incomplete_history(self):
        x = np.arange(11, dtype=float)
        d = pd.DataFrame(
            {
                "s": x.astype(int),
                "flight_id": 1,
                "latitude": 0.0,
                "longitude": x * 0.002,
                "altitude": 12000.0,
            }
        )
        d.loc[10, "longitude"] = d.loc[9, "longitude"]
        t, _, _, _, fresh, _ = positions(d, {})
        self.assertEqual(t.tolist(), [10])
        self.assertTrue(fresh[3][0])
        self.assertFalse(fresh[1][0])
        self.assertEqual(len(positions(d.drop(index=6), {})[0]), 0)
        d.loc[0, "flight_id"] = 0
        self.assertEqual(len(positions(d, {})[0]), 0)


if __name__ == "__main__":
    unittest.main()
