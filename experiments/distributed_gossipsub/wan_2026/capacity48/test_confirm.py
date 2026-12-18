import os
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import confirm
import hosted
import pilot
import sequence
from core.design import schedule, topology


def synthetic(wins=24):
    data = {}
    for i, f in enumerate(confirm.FLEETS):
        data[f] = []
        for b in range(1, 9):
            for arm in ("A0", "B0", "A1", "B1", "A2", "B2"):
                pct = {
                    "A0": 100,
                    "B0": 100,
                    "A1": 72 if i * 8 + b <= wins else 68,
                    "B1": 68,
                    "A2": 87,
                    "B2": 94,
                }[arm]
                data[f].append(
                    {
                        "block": b,
                        "arm": arm,
                        "pct": pct,
                        "low": pct - 0.1,
                        "high": pct + 0.1,
                        "eligible": True,
                        "strict": True,
                        "shadow_pct": [72, 87] if arm == "A0" else [68, 94],
                    }
                )
    return data


class TestConfirmation(unittest.TestCase):
    def test_design(self):
        plans = confirm.verify()
        pilot_graphs = {r["graph_sha256"] for r in pilot.verify()}
        graphs = set()
        runs = set()
        for f, p in plans.items():
            self.assertEqual(p, confirm.selected(f"RUN-{f}-USD3"))
            self.assertEqual(list(range(1, 49)), [r["order"] for r in p["trials"]])
            for b in range(1, 9):
                rows = [r for r in p["trials"] if r["block"] == b]
                self.assertEqual(
                    {r["schedule"] + str(r["val_cap"]) for r in rows},
                    {"A0", "A1", "A2", "B0", "B1", "B2"},
                )
                self.assertEqual(len({r["graph_sha256"] for r in rows}), 1)
                for r in rows:
                    graphs.add(r["graph_sha256"])
                    runs.add(r["run_id"])
                    self.assertEqual(pilot.fingerprint(topology(r)), r["graph_sha256"])
                    self.assertEqual(
                        pilot.fingerprint(
                            schedule(pilot.CFG, r, pilot.PHASES[r["schedule"]])
                        ),
                        r["sends_sha256"],
                    )
        self.assertEqual((len(graphs), len(runs)), (24, 144))
        self.assertFalse(graphs & pilot_graphs)
        self.assertEqual(confirm.selected("RUN-48-USD3"), pilot.plan())

    def test_threshold(self):
        self.assertGreater(confirm.tail(24, 16, 0.5), 0.05)
        self.assertLess(confirm.tail(24, 17, 0.5), 0.05)
        self.assertEqual(confirm.evaluate(synthetic(17))["status"], "confirmed")
        self.assertEqual(confirm.evaluate(synthetic(16))["status"], "not_confirmed")

    def test_gates(self):
        data = synthetic()
        data["F1"][0]["strict"] = False
        self.assertEqual(confirm.evaluate(data)["strict"]["F1"]["complete"], 7)
        data["F1"][0]["eligible"] = False
        self.assertEqual(confirm.evaluate(data)["joint_wins"], 23)
        data["F1"][6]["eligible"] = False
        self.assertEqual(confirm.evaluate(data)["status"], "insufficient")
        for arm, key, value, gate in (
            ("A1", "low", 65, "positive_clock_lower_means"),
            ("A0", "pct", 98, "unlimited_control"),
        ):
            data = synthetic()
            for rows in data.values():
                for r in rows:
                    if r["arm"] == arm:
                        r[key] = value
            self.assertFalse(confirm.evaluate(data)["gates"][gate])

    def test_deployments(self):
        data = synthetic()
        sessions = [
            {
                "fleet": f,
                "trials": data[f],
                "finished": 2 * i + 1,
                "lock": {
                    "prefix": f,
                    "binary": "build",
                    "commit": "code",
                    "created": 2 * i,
                },
            }
            for i, f in enumerate(confirm.FLEETS)
        ]
        self.assertEqual(confirm.combine(sessions)["analysis"]["joint_wins"], 24)
        for key, value in (
            ("prefix", "F1"),
            ("commit", "changed"),
            ("binary", "changed"),
            ("created", 0),
        ):
            with (
                patch.dict(sessions[1]["lock"], {key: value}),
                self.assertRaises(ValueError),
            ):
                confirm.combine(sessions)
        with self.assertRaises(ValueError):
            confirm.combine(sessions[:2])

    def test_reject_pilot_and_wrong_consent(self):
        plan = confirm.verify()["F1"]
        with (
            patch.object(
                confirm, "read", return_value={"plan": pilot.fingerprint(pilot.plan())}
            ),
            self.assertRaises(ValueError),
        ):
            confirm.session(pilot.BASE, plan)

        with (
            patch.dict(os.environ, {"CAPACITY_BATCH": "CHECK"}, clear=True),
            self.assertRaises(ValueError),
        ):
            hosted.start(None, None, None)
        with (
            patch.dict(
                os.environ,
                {"CAPACITY_BATCH": "RUN-F1-USD3", "PILOT_CONSENT": "RUN-48-USD3"},
                clear=True,
            ),
            self.assertRaises(hosted.Fail),
        ):
            hosted.start(None, None, None)

    def test_prepublication_only(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work)
            for i in range(8):
                (path / f"{i}.stderr").touch()
            self.assertFalse(hosted.retryable_start(path))
            (path / "0.stderr").write_bytes(b"failed to dial: i/o timeout")
            self.assertTrue(hosted.retryable_start(path))
            (path / "manifest.json").touch()
            self.assertFalse(hosted.retryable_start(path))

    def test_sequence(self):
        def row(n, batch):
            return {
                "id": n,
                "display_title": f"TNC capacity48 RUN-F{batch}-USD3",
                "run_attempt": 1,
                "head_sha": "sha",
                "conclusion": "success",
            }

        def check(*runs):
            sequence.check(
                [{"total_count": len(runs), "workflow_runs": runs}],
                "RUN-F2-USD3",
                2,
                "sha",
            )

        check(row(1, 1), row(2, 2))
        frozen = "c931774a6dfd01d81c62a8e38a279df27038a794"
        first = dict(row(50207661872, 1), head_sha=frozen)
        setup = dict(row(50215359439, 2), head_sha=frozen, conclusion="failure")
        check(first, setup, row(2, 2))
        dispatch = "28bb32fc3f06bf33ecc9209bd924ff4a111f59a7"

        def third_setup(failure):
            rows = [
                first,
                setup,
                dict(row(50218119955, 2), head_sha=dispatch),
                failure,
                row(4, 3),
            ]
            sequence.check(
                [{"total_count": len(rows), "workflow_runs": rows}],
                "RUN-F3-USD3",
                4,
                "sha",
            )

        cpu = dict(row(50225179580, 3), head_sha=dispatch, conclusion="failure")
        third_setup(cpu)
        with self.assertRaises(ValueError):
            third_setup(dict(cpu, id=7))
        with self.assertRaises(ValueError):
            check(first, dict(setup, conclusion="success"), row(2, 2))
        with self.assertRaises(ValueError):
            check(dict(first, id=5), setup, row(2, 2))
        failed = dict(
            row(50205734473, 1),
            conclusion="failure",
            head_sha="738487de6ecf0ae2c900c52272332943bc980564",
        )
        check(failed, row(1, 1), row(2, 2))
        with self.assertRaises(ValueError):
            check(dict(failed, id=3), row(1, 1), row(2, 2))
        for other in (
            [],
            [row(1, 1), row(3, 2)],
            [dict(row(1, 1), conclusion="failure")],
        ):
            with self.assertRaises(ValueError):
                check(row(2, 2), *other)
