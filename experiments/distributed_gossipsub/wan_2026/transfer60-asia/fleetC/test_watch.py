from pathlib import Path
import json, unittest
from unittest.mock import patch
import capacity
import budget60


class Checks(unittest.TestCase):
    def test_budget(self):
        self.assertFalse(budget60.estimate(1.5, 50)["stop"])
        self.assertTrue(budget60.estimate(2.5, 0)["stop"])
        self.assertTrue(budget60.estimate(2, 121)["stop"])
        with self.assertRaises(ValueError):
            budget60.estimate(-1, 0)

    def test_capacity(self):
        account = {"droplet_limit": 10, "status": "active"}
        size = dict(
            slug="c-4",
            available=True,
            price_hourly=0.125,
            regions=capacity.original.copy(),
            vcpus=4,
            memory=8192,
        )
        workers = []

        def run():
            with (
                patch.object(capacity, "read", side_effect=[account, workers, [size]]),
                patch.object(Path, "exists", return_value=False),
            ):
                return capacity.status()["candidate"]

        self.assertTrue(run())
        size["regions"].remove("sgp1")
        self.assertFalse(run())
        size["regions"].append("sgp1")
        size["price_hourly"] = 0.14
        self.assertFalse(run())
        size["price_hourly"] = 0.125
        workers.append(dict(name=capacity.prefix + "-0-sfo2"))
        self.assertFalse(run())
        workers.clear()
        account["droplet_limit"] = 7
        self.assertFalse(run())


if __name__ == "__main__":
    unittest.main()
