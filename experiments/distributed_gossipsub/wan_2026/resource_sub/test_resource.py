import functools
import operator
import unittest
from unittest.mock import patch

import numpy as np

import fleet
from audit import analyze, qualify
from core.design import schedule, topology
from core.model import delay_aware
from freeze import calibrate, fifo, greedy
from protocol import CFG, assignments, bind


class Study(unittest.TestCase):
    def test_count(self):
        rows = functools.reduce(operator.iadd, [assignments(f) for f in range(4)], [])
        self.assertEqual(len({r["run_id"] for r in rows}), 588)
        self.assertEqual(len({r["topology_seed"] for r in rows}), 28)
        for f in range(1, 4):
            for b in range(1, 9):
                x = [r for r in assignments(f) if r["block"] == b]
                self.assertEqual(
                    len({(r["arm"], r["schedule"], r["level"]) for r in x}), 24
                )
                self.assertTrue(all(topology(y) == topology(x[0]) for y in x))
        self.assertEqual(
            len(schedule(CFG, rows[0], CFG["phases"][rows[0]["schedule"]])), 800
        )

    def test_service(self):
        x = np.full((1, 50, 32, 16), np.nan)
        x[0, 0, 20, :3] = [0, 0, 50]
        fn = fifo(x, [0] * 16)
        self.assertAlmostEqual(fn(20)[0] * 24800, 2)
        self.assertAlmostEqual(fn(25)[0] * 24800, 3)
        self.assertAlmostEqual(fn(5)[0] * 24800, 0)

    def test_slots(self):
        x = np.full((1, 50, 32, 16), np.nan)
        x[0, :3, 17, :2] = 0
        x[0, 0, 22, :3] = 5
        path = greedy(x, [0] * 16)
        self.assertEqual(path[33][0][17], 2)
        self.assertAlmostEqual(path[33][1] * 24800, 7)
        self.assertAlmostEqual(path[35][1] * 24800, 9)

    def test_freeze_and_audit(self):
        rng = np.random.default_rng(10)
        x = rng.uniform(10, 53, (12, 50, 32, 16))
        for i in range(16):
            x[:, :, i, i] = np.nan
        delay = delay_aware(x[:8].reshape(-1, 32, 16), CFG)["phases_ms"]
        grid = calibrate(x, x, delay)
        self.assertEqual(len(set(grid["budgets"].values())), 3)
        data = {}
        for r in assignments(1):
            y = bind(r, grid)
            if y.get("slots"):
                self.assertEqual(sum(y["slots"]), grid["budgets"][y["level"]])
            v = (
                0.94
                if r["schedule"] == "guided" or r["level"] in ("high", "free")
                else 0.85
            )
            data[r["arm"], r["schedule"], r["level"]] = np.full((3, 8, 3), v)
        stats = analyze(data, grid)
        self.assertGreater(stats["T4"]["robust_grid_saving"]["delay"], 0)
        data["T4", "delay", "low"][:, :, 2] = 0.96
        self.assertEqual(analyze(data, grid)["T4"]["robust_grid_saving"]["delay"], 0)
        data["T6", "feedback", "high"][0, :2] = np.nan
        self.assertIsNone(analyze(data, grid)["T6"]["robust_grid_saving"]["feedback"])

    def test_fixed_denominator(self):
        a = np.full((3, 8), 0.9)
        a[:, 0] = np.nan
        self.assertTrue(qualify(a)["qualifies"])
        a[0, 1] = 0.899
        self.assertFalse(qualify(a)["qualifies"])

    def test_quota_price_region(self):
        spec = {
            "slug": "c-4",
            "available": True,
            "vcpus": 4,
            "memory": 8192,
            "regions": fleet.SITES,
            "price_hourly": 0.125,
        }
        with (
            patch.object(fleet, "inventory", return_value=({}, [], 0)),
            patch.object(fleet, "listing", return_value=[spec]),
            patch.object(
                fleet,
                "request",
                return_value={"account": {"status": "active", "droplet_limit": 4}},
            ),
        ):
            fleet.preflight("test")
            spec["price_hourly"] = 0.126
            with self.assertRaises(fleet.Fail):
                fleet.preflight("test")
            spec.update(price_hourly=0.125, regions=["nyc3"])
            with self.assertRaises(fleet.Fail):
                fleet.preflight("test")

    def test_hard_stop(self):
        import hosted

        with self.assertRaises(fleet.Fail):
            hosted.prepare(0, "invalid")
        with patch.dict("os.environ", {}, clear=True), self.assertRaises(fleet.Fail):
            fleet.identity()
        with self.assertRaises(fleet.Fail):
            fleet.cleanup("tncb-" + "a" * 20)

    def test_readiness_bounds(self):
        from pathlib import Path

        from freeze import deployment

        def archive(pair):
            host = "x,2,0,0,0,0,0,0,0,0," + str(pair / 2000) + ",0,Normal"
            return [
                {"prefix": "test", "created": 1},
                {"prefix": "test", "verified_empty": True, "finished": 2},
                [[host] * 4] * 3,
            ]

        with patch("freeze.read", side_effect=archive(6.49)):
            self.assertEqual(deployment(Path("."))["prefix"], "test")
        with (
            patch("freeze.read", side_effect=archive(6.51)),
            self.assertRaises(ValueError),
        ):
            deployment(Path("."))

    def test_cleanup(self):
        with (
            patch.object(
                fleet,
                "inventory",
                side_effect=[
                    ({0: {"id": 55}}, [{"id": 10}], 2),
                    ({}, [], 1),
                    ({}, [], 1),
                ],
            ),
            patch.object(fleet, "request") as api,
        ):
            fleet.cleanup("tncrs-" + "c" * 20, lambda t: None)
            self.assertEqual(
                [c.args for c in api.call_args_list],
                [("/droplets/55", "DELETE"), ("/account/keys/10", "DELETE")],
            )
