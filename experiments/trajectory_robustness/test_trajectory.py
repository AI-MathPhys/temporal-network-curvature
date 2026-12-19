"""Small deterministic checks independent of downloaded data."""

import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
import pandas as pd
from episodes import episodes, examples
from flights import bounds, cascade
from metrics import boot_tail, comparison, count_hist, rank_tail_spectrum
from verify import check_reproduction, flight_counts


def run(d, dwell=2, gap=2, stride=1, facing=None):
    gaze = np.asarray(facing if facing is not None else [True] * len(d))
    return episodes(
        np.asarray(d, dtype=float),
        gaze,
        5.0,
        dwell,
        gap,
        stride,
        1.2,
        facing is not None,
    )


class EpisodeTests(unittest.TestCase):
    def test_one_per_run(self):
        self.assertEqual(
            run([9, 5, 4, 5.5, 7, 4, 7, 7, 3, 4]),
            [(1, 2, 6, False, False), (8, 9, 10, False, True)],
        )

    def test_censoring(self):
        self.assertEqual(
            run([4, 4, np.nan, 4, 4, 7, 7, 8, 4, 4, np.nan]),
            [(0, 1, 2, True, True), (3, 4, 5, True, False), (8, 9, 10, False, True)],
        )

    def test_persistence_and_orientation(self):
        self.assertEqual(run([9, 4, 6, 4, 7]), [])
        self.assertEqual(
            run([9, 4, 4, 4, 7, 7], facing=[0, 0, 1, 0, 0, 0]),
            [(2, 3, 4, False, False)],
        )

    def test_stride_cannot_bridge_missing(self):
        self.assertEqual(
            run([9, 4, 4, np.nan, 4, 4, 4, 8, 8], dwell=4, stride=2),
            [(4, 6, 8, True, False)],
        )

    def test_history_requires_confirmation(self):
        pos = np.zeros((12, 3, 2))
        pos[:, 0, 0] = np.arange(12)
        events = pd.DataFrame(
            {
                "a": [0],
                "b": [1],
                "start": [5],
                "confirmed": [7],
                "left": [False],
                "view": ["primary"],
            }
        )
        rows = examples(pos, None, events)
        self.assertEqual(list(rows.count_primary), [0, 1])

    def test_all_ranks(self):
        x = np.array([1, 1, 5])
        y = np.array([3, 4])
        s = comparison(x, y)
        self.assertEqual(s["order"], "crossing_spectra")
        self.assertAlmostEqual(s["distance"], 1 / 7)
        a = boot_tail(np.array([np.bincount(x)]), np.ones((1, 1)))
        np.testing.assert_allclose(a[0, 1:], rank_tail_spectrum(x)[:-1])

    def test_partial_windows_and_directions(self):
        events = pd.DataFrame(
            {"start": [0, 4, 4, 5, 10], "a": [0, 0, 1, 0, 1], "b": [1, 1, 0, 1, 0]}
        )
        self.assertEqual(list(count_hist(events, 12, 5)), [0, 2, 1])

    def test_no_tie_chaining(self):
        for t, expected in [([0, 0], 2), ([0, 1], 3)]:
            args = (
                np.array(t),
                np.array([0, 1]),
                np.array([1, 2]),
                np.ones(2),
                3,
                2.0,
                0,
            )
            self.assertEqual(cascade(*args, 17), expected)
            self.assertAlmostEqual(bounds(*args)[5], expected, places=10)


class ReconstructionTests(unittest.TestCase):
    def test_route_direction_and_clock_boundaries(self):
        legs = {
            "utc_day": np.array("2022-06-27"),
            "first": np.array([0, 1799, 1800, 3599]),
            "last": np.array([100, 1801, 2000, 3600]),
            "a": np.array([0, 0, 1, 0]),
            "b": np.array([1, 1, 0, 1]),
            "airports": np.array(["AAAA", "BBBB"]),
        }
        audit = {"unique_legs": 4, "airports": 2}
        counts = flight_counts(legs, audit)
        np.testing.assert_array_equal(counts[3600, "primary"], [3, 1])
        np.testing.assert_array_equal(counts[3600, "floor300"], [3, 1])
        np.testing.assert_array_equal(counts[3600, "last"], [2, 1, 1])
        np.testing.assert_array_equal(counts[1800, "primary"], [2, 1, 1])
        for field, value in [("last", 0), ("last", 86400), ("a", 1), ("b", 2)]:
            bad = dict(legs)
            bad[field] = legs[field].copy()
            bad[field][0] = value
            with self.assertRaises(AssertionError):
                flight_counts(bad, audit)

    def test_reproduction_rejects_missing_or_changed_results(self):
        with TemporaryDirectory() as directory:
            work = Path(directory)
            public = work / "published"
            rel = Path("fish/motion.csv")
            for root in (public, work / "results"):
                (root / rel).parent.mkdir(parents=True)
            (public / rel).write_text("model,mse\nprimary,0.25\n")
            with self.assertRaises(AssertionError):
                check_reproduction(work, public)
            (work / "results" / rel).write_text("model,mse\nprimary,0.26\n")
            with self.assertRaises(AssertionError):
                check_reproduction(work, public)


if __name__ == "__main__":
    unittest.main()
