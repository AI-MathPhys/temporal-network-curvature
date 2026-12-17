import os
import unittest
from collections import Counter
from unittest.mock import patch

import fleet
import hosted
from analysis import report
from core.controller import clock_envelope
from core.design import schedule, topology
from pilot import CFG, PHASES, verify


def sample():
    return [
        {
            "block": b,
            "arm": a,
            "eligible": True,
            "strict": True,
            "pct": v,
            "low": v - 1,
            "high": v + 1,
            "shadow_pct": [75, 85] if a == "A0" else [60, 95],
        }
        for b in range(1, 9)
        for a, v in zip(["A0", "B0", "A1", "B1", "A2", "B2"], [99, 99, 70, 60, 80, 91])
    ]


class Design(unittest.TestCase):
    def test_lock(self):
        rows = verify()
        self.assertEqual(len({r["run_id"] for r in rows}), 48)
        self.assertEqual(len({r["graph_sha256"] for r in rows}), 8)
        self.assertEqual(
            {k: sum(r["val_cap"] == k for r in rows) for k in range(3)},
            {0: 16, 1: 16, 2: 16},
        )
        for block in range(1, 9):
            items = [r for r in rows if r["block"] == block]
            self.assertEqual(len({r["graph_sha256"] for r in items}), 1)
            self.assertEqual(len({(r["schedule"], r["val_cap"]) for r in items}), 6)
            self.assertEqual(len({r["sends_sha256"] for r in items}), 2)
        for row in rows:
            edges = topology(row)
            self.assertLessEqual(
                max(
                    Counter(
                        (a, b % 8) for i, j in edges for a, b in [(i, j), (j, i)]
                    ).values()
                ),
                8,
            )
            sends = schedule(CFG, row, PHASES[row["schedule"]])
            self.assertEqual(len(sends), 800)
            self.assertEqual(
                Counter(x[1] for x in sends), Counter({i: 50 for i in range(16)})
            )
            self.assertTrue(all(0 <= ns < 20e9 for ns, _ in sends))
        with self.assertRaises(ValueError):
            schedule(CFG, rows[0], [0] * 16)

    def test_gate(self):
        m = sample()
        self.assertTrue(report(m)["advance"])
        self.assertEqual(report(m)["mean_pp"]["gain2"], 11)
        m[1]["eligible"] = False
        self.assertEqual(report(m)["complete"], 7)
        self.assertTrue(report(m)["advance"])
        m[6]["eligible"] = False
        self.assertFalse(report(m)["advance"])
        self.assertTrue(report(m, "strict")["advance"])
        with self.assertRaises(ValueError):
            report(sample() + sample()[:1])

    def test_two_directions(self):
        for arm, attr, new in [
            ("B2", "pct", 81),
            ("A1", "low", 58),
            ("A0", "shadow_pct", [50, 85]),
        ]:
            m = sample()
            for r in m:
                if r["arm"] == arm:
                    r[attr] = new
            self.assertFalse(report(m)["advance"])
        m = sample()
        for i in (2, 8):
            m[i]["pct"] = 59
        self.assertGreater(report(m)["mean_pp"]["gain1"], 3)
        self.assertFalse(report(m)["advance"])

    def test_clock(self):
        c = "ref,2,0,0.0001,0,0,0,0,0,0.002,0.001,0,Normal"
        seq = [x for j in range(14) for x in (str((j * 3 - 12) * 10**9), c)]
        m = {"clocks_before": [c] * 8, "start": {"T0": 0, "Duration": 20 * 10**9}}
        post = {"samples": [seq] * 8, "clocks_after": [c] * 8, "drift_ns": [0] * 8}
        self.assertAlmostEqual(clock_envelope(m, post), 4.2)
        seq[0] = str(10**9)
        with self.assertRaises(ValueError):
            clock_envelope(m, post)


class Safety(unittest.TestCase):
    def test_clock_wait(self):
        with patch.object(hosted.time, "sleep"), patch.object(
            hosted, "clocks", side_effect=[ValueError("clock"), []]
        ) as check:
            hosted.wait_for_clocks(["test"])
            self.assertEqual(check.call_count, 2)
            check.assert_called_with(["test"], 6.5)
        with patch.object(hosted, "clocks", side_effect=OSError("transport")):
            with self.assertRaises(OSError):
                hosted.wait_for_clocks(["test"])

    tag = "tncb-" + "c" * 20

    def test_budget_and_identity(self):
        self.assertAlmostEqual(hosted.budget(3600, 2**30), 0.58144)
        for args in [(0, -1), (fleet.MAX_AGE, 0), (3000, 160 * 2**30)]:
            with self.assertRaises(fleet.Fail):
                hosted.budget(*args)
        with patch.dict(os.environ, {}, clear=True), self.assertRaises(fleet.Fail):
            fleet.identity()

    def test_read_only_price_and_quota(self):
        size = {
            "slug": fleet.machine(self.tag)[0],
            "price_hourly": 0.07143,
            "available": True,
            "vcpus": 4,
            "memory": 8192,
            "regions": list(set(fleet.SITES)),
        }
        account = {"status": "active", "droplet_limit": 8}
        with (
            patch.object(fleet, "request", return_value={"account": account}) as api,
            patch.object(
                fleet,
                "listing",
                side_effect=lambda p, k: [size] if p == "sizes" else [],
            ),
        ):
            fleet.preflight(self.tag)
            for field, value in [
                ("regions", ["sfo2"]),
                ("available", False),
                ("price_hourly", 0.072),
            ]:
                with patch.dict(size, {field: value}), self.assertRaises(fleet.Fail):
                    fleet.preflight(self.tag)
            account["droplet_limit"] = 7
            with self.assertRaises(fleet.Fail):
                fleet.preflight(self.tag)
            self.assertTrue(all(c.args == ("/account",) for c in api.call_args_list))

    def test_partial_cleanup(self):
        machines = [
            {
                "name": f"{self.tag}-{site}-{i}",
                "id": 200 + i,
                "size_slug": fleet.machine(self.tag)[0],
                "region": {"slug": site},
            }
            for i, site in enumerate(fleet.SITES)
        ]
        keys = [
            {
                "name": self.tag,
                "id": 50,
                "public_key": "ssh-ed25519 example " + self.tag,
            }
        ]

        def listing(path, key):
            return (machines if path == "droplets" else keys) + [
                {"name": "unrelated", "id": 8}
            ]

        def delete(path, method):
            self.assertEqual(method, "DELETE")
            group = machines if path.startswith("/droplets/") else keys
            item = next(x for x in group if path.endswith("/" + str(x["id"])))
            group.remove(item)

        with (
            patch.object(fleet, "listing", side_effect=listing),
            patch.object(fleet, "request", side_effect=delete) as api,
        ):
            self.assertEqual(len(fleet.inventory(self.tag)[0]), 8)
            machines.pop(1)
            machines.pop(2)
            fleet.cleanup(self.tag, pause=lambda _: None)
            self.assertEqual(api.call_count, 7)
            self.assertFalse(machines or keys)
            with self.assertRaises(fleet.Fail):
                fleet.cleanup("", pause=lambda _: None)
