"""Check the public tables and optionally replay the public event archive offline."""

import argparse
import csv
import gzip
import json
import math
import re
import zipfile
from pathlib import Path

import pilot
from analysis import report, require
from core.design import digest, schedule

RESULTS = pilot.BASE / "results"


def table(name):
    with (RESULTS / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def streams():
    rows = table("workers.csv")
    expected = {f"{r['run_id']}/{i}.jsonl.gz" for r in pilot.verify() for i in range(8)}
    sums = {r["run"] + "/" + r["file"]: r["sha256"] for r in rows}
    require(sums.keys() == expected and len(rows) == 384, "worker inventory")
    return sums


def checked(data, sha):
    require(
        digest(data) == sha and data[:10] == bytes.fromhex("1f8b08000000000000ff"),
        "worker digest or gzip header",
    )
    for line in gzip.decompress(data).splitlines():
        rec = json.loads(line)
        require(
            rec.keys()
            == {
                "peer",
                "mesh",
                "changes",
                "events",
                "rpc_sent",
                "rpc_received",
                "duplicates",
                "drops",
            },
            "unexpected worker keys",
        )
        require(
            all(
                type(rec[k]) is int
                for k in ("peer", "rpc_sent", "rpc_received", "duplicates", "drops")
            ),
            "worker counters",
        )
        peer_id = r"12D3KooW[1-9A-HJ-NP-Za-km-z]{44}"
        require(all(re.fullmatch(peer_id, s) for s in rec["mesh"] or []), "mesh id")
        require(
            all(
                re.fullmatch(r"[0-9]{19} [+-]" + peer_id, s)
                for s in rec["changes"] or []
            ),
            "mesh change",
        )
        for e in rec["events"]:
            require(
                e.keys()
                == {"Kind", "Peer", "Pub", "ID", "At", "Sent", "Window", "Rank"}
                and e["Kind"]
                in ("attempt", "published", "delivery", "accept", "reject")
                and all(type(v) is int for k, v in e.items() if k != "Kind"),
                "event schema",
            )
        yield rec


def pack(source, target):
    """Copy only explicitly enumerated, schema-checked, hashed worker streams."""
    with zipfile.ZipFile(target, "x") as z:
        for name, sha in sorted(streams().items()):
            data = (source / name).read_bytes()
            require(len(list(checked(data, sha))) == 4, "peer count")
            z.writestr(zipfile.ZipInfo(name), data)


def replay(z, sums, row, t):
    sends = schedule(pilot.CFG, row, pilot.PHASES[row["schedule"]])
    offered, delivered, attempts, published, peers = set(), {}, {}, set(), set()
    rejected = timely = 0
    shadow = [0, 0]
    for slot in range(8):
        name = f"{row['run_id']}/{slot}.jsonl.gz"
        for rec in checked(z.read(name), sums[name]):
            i = rec["peer"]
            require(i % 8 == slot and i not in peers and rec["drops"] == 0, "worker")
            peers.add(i)
            for e in rec["events"]:
                mid, pub, kind = e["ID"], e["Pub"], e["Kind"]
                require(
                    i == e["Peer"] and 1 <= mid <= 800 and sends[mid - 1][1] == pub,
                    "event identity",
                )
                key = i, mid
                lag = e["At"] - e["Sent"]
                if kind == "published":
                    published.add(mid)
                elif kind == "attempt":
                    attempts[mid] = e["Sent"]
                elif kind == "delivery":
                    delivered.setdefault(key, (lag, 0 if i % 8 == pub % 8 else 8000000))
                else:
                    require(key not in offered, "duplicate offer")
                    offered.add(key)
                    rejected += kind == "reject"
                    if lag <= 140000000:
                        timely += kind == "accept"
                        for k in (1, 2):
                            shadow[k - 1] += e["Rank"] <= k
    require(
        len(published) == len(attempts) == 800 and peers == set(range(32)),
        "incomplete trial",
    )
    require(
        (len(offered), rejected, timely)
        == (t["offers"], t["rejected"], t["timely_admitted"]),
        "validator totals",
    )
    for key, sign in (("low", 1), ("high", -1), ("pct", 0)):
        n = sum(lag + sign * d <= 140000000 for lag, d in delivered.values())
        require(math.isclose(n * 100 / 24800, t[key]), "deadline " + key)
    require(math.isclose(len(delivered) * 100 / 24800, t["eventual_pct"]), "eventual")
    if not row["val_cap"]:
        require([n * (100 / 24800) for n in shadow] == t["shadow_pct"], "shadow")


def verify(archive=None):
    rows = pilot.verify()
    sums = streams()
    a = pilot.read(RESULTS / "analysis.json")
    trials = a["trials"]
    require(
        a["mode"] == "live"
        and report(trials) == a["primary"]
        and report(trials, "strict") == a["original_strict"],
        "analysis",
    )
    for b, c in zip(a["primary"]["blocks"], table("blocks.csv"), strict=True):
        require(b == {k: float(v) for k, v in c.items()}, "block CSV")
    for row, t, c in zip(rows, trials, table("trials.csv"), strict=True):
        require(
            t["run"] == row["run_id"]
            and t["arm"] == row["schedule"] + str(row["val_cap"])
            and row["block"] == t["block"],
            "assignment",
        )
        require(
            all(c[k] == ("" if v is None else str(v)) for k, v in t.items()),
            "trial CSV",
        )
        require(
            [
                int(c[k])
                for k in ("order", "seed", "published", "possible_pairs", "on_time")
            ]
            == [row["order"], row["topology_seed"], 800, 24800, round(t["pct"] * 248)],
            "counts",
        )
    if archive:
        require(
            digest(archive.read_bytes())
            == (RESULTS / "archive.sha256").read_text().split()[0],
            "archive digest",
        )
        with zipfile.ZipFile(archive) as z:
            require(sorted(z.namelist()) == sorted(sums), "archive members")
            for row, t in zip(rows, trials, strict=True):
                replay(z, sums, row, t)
    print(
        "Verified 48 trials and matched reports"
        + (" including 384 worker streams" if archive else "")
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("archive", nargs="?", type=Path)
    verify(parser.parse_args().archive)
