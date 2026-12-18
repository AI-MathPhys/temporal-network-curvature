"""Read workflow history before a confirmation rental. No cloud client."""

import json
import os
import sys

from analysis import require
from confirm import FLEETS, selected


def check(pages, batch, current, sha):
    target = selected(batch)["fleet"]
    history = [r for page in pages for r in page["workflow_runs"]]
    require(
        len({r["id"] for r in history}) == pages[0]["total_count"],
        "incomplete workflow history",
    )
    # Reviewed setup-only failure. No manifest or publication order existed.
    history = [
        r
        for r in history
        if not (
            r["id"] == 50205734473
            and r["head_sha"] == "738487de6ecf0ae2c900c52272332943bc980564"
            and r["run_attempt"] == 1
            and r["conclusion"] == "failure"
            and r["display_title"] == "TNC capacity48 RUN-F1-USD3"
        )
    ]
    frozen = "c931774a6dfd01d81c62a8e38a279df27038a794"
    history = [
        r
        for r in history
        if not (
            r["id"] == 50215359439
            and r["head_sha"] == frozen
            and r["run_attempt"] == 1
            and r["conclusion"] == "failure"
            and r["display_title"] == "TNC capacity48 RUN-F2-USD3"
        )
    ]
    second = "28bb32fc3f06bf33ecc9209bd924ff4a111f59a7"
    history = [
        r
        for r in history
        if not (
            r["id"] == 50225179580
            and r["head_sha"] == second
            and r["run_attempt"] == 1
            and r["conclusion"] == "failure"
            and r["display_title"] == "TNC capacity48 RUN-F3-USD3"
        )
    ]
    history = [
        r
        for r in history
        if not (
            r["id"] == 50227639864
            and r["head_sha"] == "f42ebd00a39b701dc356710781134aaced09973a"
            and r["run_attempt"] == 1
            and r["conclusion"] == "failure"
            and r["display_title"] == "TNC capacity48 RUN-F3-USD3"
        )
    ]
    history = [
        r
        for r in history
        if not (
            r["id"] == 50228742058
            and r["head_sha"] == "7c950bcb46ffd92628c00740a5178e71c91403fb"
            and r["run_attempt"] == 1
            and r["conclusion"] == "failure"
            and r["display_title"] == "TNC capacity48 RUN-F3-USD3"
        )
    ]
    prefix = "TNC capacity48 "
    require(
        any(
            r["id"] == current
            and r["display_title"] == prefix + batch
            and r["head_sha"] == sha
            for r in history
        ),
        "missing current run",
    )
    for f in FLEETS:
        title = prefix + f"RUN-{f}-USD3"
        seen = [
            r for r in history if r["id"] != current and r["display_title"] == title
        ]
        if f < target:
            require(
                len(seen) == 1
                and seen[0]["conclusion"] == "success"
                and (
                    seen[0]["head_sha"] == sha
                    or (
                        f == "F1"
                        and seen[0]["id"] == 50207661872
                        and seen[0]["head_sha"] == frozen
                    )
                    or (
                        f == "F2"
                        and seen[0]["id"] == 50218119955
                        and seen[0]["head_sha"] == second
                    )
                )
                and seen[0]["run_attempt"] == 1,
                "missing or changed prerequisite",
            )
        else:
            require(not seen, "prior dispatch exists, review before continuing")


if __name__ == "__main__":
    check(
        json.load(sys.stdin),
        os.environ["CAPACITY_BATCH"],
        int(os.environ["GITHUB_RUN_ID"]),
        os.environ["GITHUB_SHA"],
    )
