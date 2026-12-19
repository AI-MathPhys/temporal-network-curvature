"""Small deterministic checks independent of downloaded data."""

import unittest

import numpy as np
import pandas as pd
from episodes import episodes, examples
from flights import bounds, cascade
from metrics import boot_tail, comparison, count_hist, rank_tail_spectrum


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


if __name__ == "__main__":
    unittest.main()
