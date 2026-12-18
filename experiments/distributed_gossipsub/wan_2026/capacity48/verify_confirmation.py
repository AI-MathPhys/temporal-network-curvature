"""Create an allowlisted public archive or check it offline. Python 3.11+."""

import argparse
import csv
import json
import re
import tempfile
import zipfile
from pathlib import Path

import confirm
import pilot
from analysis import extract, require
from core.controller import connected
from core.design import digest
from verify_results import checked

RESULTS = confirm.LOCK / "results"
FILES = [f"{i}.jsonl.gz" for i in range(8)] + [
    "manifest.json",
    "post.json",
    "resources.json",
    "summary.json",
]
BINARY = "596919568c82cdc1bdf4249b96e293f3f45704c6abc55902addd3ac68ac2edec"
SOURCE = "c931774a6dfd01d81c62a8e38a279df27038a794"


def encoded(value):
    return (
        json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n"
    ).encode()


def clock(text):
    fields = text.strip().split(",")[-12:]
    require(
        len(fields) == 12
        and fields[-1] == "Normal"
        and all(re.fullmatch(r"-?\d+(?:\.\d+)?", v) for v in fields[:-1]),
        "clock data",
    )
    return "redacted," + ",".join(fields)


def measurements(directory, row):
    """Replace all endpoints with peer IDs, slot indices and redacted clock references."""
    original = pilot.read(directory / "checksums.json")
    files = {}
    for name in FILES[:8]:
        data = (directory / name).read_bytes()
        require(len(list(checked(data, original[name]))) == 4, "worker schema")
        files[name] = data
    m = pilot.read(directory / "manifest.json")
    post = pilot.read(directory / "post.json")
    require(set(post) == {"clocks_after", "samples", "drift_ns"}, "post schema")
    require(
        set(m)
        == {
            "manifest",
            "trial",
            "specs",
            "worker",
            "clocks_before",
            "mesh_ready",
            "start",
            "mode",
            "epoch_offsets_ns",
        }
        and set(m["manifest"]) == {"Addrs", "Edges"}
        and set(m["start"]) == {"Duration", "Drain", "Schedule", "T0"},
        "manifest schema",
    )
    require(
        m["trial"] == row and m["worker"] == BINARY and type(m["start"]["T0"]) is int,
        "trial identity",
    )
    for i, spec in enumerate(m["specs"]):
        spec["IP"] = f"slot-{i}"
    ids = [addr.split("/")[-1] for addr in m["manifest"]["Addrs"]]
    require(
        len(set(ids)) == len(ids) == 32
        and all(re.fullmatch(r"12D3KooW[1-9A-HJ-NP-Za-km-z]{44}", p) for p in ids),
        "peer IDs",
    )
    m["manifest"]["Addrs"] = ids
    require(
        all(
            k.isdigit() and set(peers) <= set(ids)
            for snap in m["mesh_ready"]
            for k, peers in snap.items()
        ),
        "initial peer IDs",
    )
    require(connected(ids, m["mesh_ready"]), "initial mesh")
    m["clocks_before"] = list(map(clock, m["clocks_before"]))
    post["clocks_after"] = list(map(clock, post["clocks_after"]))
    for series in post["samples"]:
        require(all(t.isdigit() for t in series[::2]), "timestamp")
        series[1::2] = list(map(clock, series[1::2]))
    require(all(type(d) is int for d in post["drift_ns"]), "drift")
    resources = pilot.read(directory / "resources.json")
    for rec in resources:
        require(set(rec) == {"before", "after"}, "resource fields")
        for snap in rec.values():
            for key, value in snap.items():
                require(
                    key
                    in {
                        "MemAvailable:",
                        "VmHWM:",
                        "VmRSS:",
                        "cpu",
                        "eth0:",
                        "eth1:",
                        "lo:",
                        "wg0:",
                    }
                    and re.fullmatch(
                        r"\s*" + re.escape(key) + r"(?:\s+\d+)+(?:\s+kB)?\s*", value
                    ),
                    "resource counter",
                )
    # Full original replay has already matched summary.json to the worker streams.
    for name, obj in (
        ("manifest.json", m),
        ("post.json", post),
        ("resources.json", resources),
        ("summary.json", pilot.read(directory / "summary.json")),
    ):
        data = encoded(obj)
        require(
            not re.search(
                rb"(?:\d+\.){3}\d+|PRIVATE KEY|dop_v1_|github_pat_|ghp_|ssh-|https?://|@",
                data,
            ),
            "private metadata",
        )
        files[name] = data
    return files


def pack(roots, archive):
    plans = confirm.verify()
    sessions = [
        confirm.session(path, plans[f])
        for f, path in zip(confirm.FLEETS, roots, strict=True)
    ]
    require(
        all(
            s["lock"]["commit"] == SOURCE and s["lock"]["binary"] == BINARY
            for s in sessions
        ),
        "study revision",
    )
    require(
        confirm.combine(sessions)["analysis"] == pilot.read(RESULTS / "analysis.json"),
        "private replay mismatch",
    )
    inventory = []
    with zipfile.ZipFile(archive, "x") as z:
        for fleet, root in zip(confirm.FLEETS, roots, strict=True):
            for row in plans[fleet]["trials"]:
                run = row["run_id"]
                for name, data in measurements(root / run, row).items():
                    member = f"{run}/{name}"
                    info = zipfile.ZipInfo(member)
                    if name.endswith(".json"):
                        info.compress_type = zipfile.ZIP_DEFLATED
                    z.writestr(info, data)
                    inventory.append([member, digest(data)])
            print(fleet, "complete", flush=True)
    with (RESULTS / "files.csv").open("w", newline="", encoding="utf-8") as fp:
        writer = csv.writer(fp, lineterminator="\n")
        writer.writerow(["member", "sha256"])
        writer.writerows(inventory)
    (RESULTS / "archive.sha256").write_bytes(
        f"{digest(archive.read_bytes())}  {archive.name}\n".encode()
    )


def read_table(name):
    with (RESULTS / name).open(encoding="utf-8", newline="") as fp:
        return list(csv.DictReader(fp))


def audit(archive):
    plans = confirm.verify()
    require(
        digest(archive.read_bytes())
        == (RESULTS / "archive.sha256").read_text().split()[0],
        "archive digest",
    )
    index = read_table("files.csv")
    sums = {r["member"]: r["sha256"] for r in index}
    expected = {
        r["run_id"] + "/" + name
        for plan in plans.values()
        for r in plan["trials"]
        for name in FILES
    }
    require(len(index) == len(expected) and sums.keys() == expected, "inventory")
    trials = {f: [] for f in plans}
    with zipfile.ZipFile(archive) as z, tempfile.TemporaryDirectory() as temp:
        require(sorted(z.namelist()) == sorted(sums), "archive members")
        for fleet, plan in plans.items():
            for row in plan["trials"]:
                run = row["run_id"]
                folder = Path(temp) / run
                folder.mkdir()
                local = {}
                for name in FILES:
                    member = f"{run}/{name}"
                    data = z.read(member)
                    require(digest(data) == sums[member], "file checksum")
                    if name == "manifest.json":
                        m = json.loads(data)
                        require(
                            connected(m["manifest"]["Addrs"], m["mesh_ready"]), "mesh"
                        )
                        # Restore the fixed, private slot labels expected by the original audit.
                        for i, s in enumerate(m["specs"]):
                            require(s["IP"] == f"slot-{i}", "slot")
                            s["IP"] = f"10.77.1.{i + 1}"
                        data = encoded(m)
                    (folder / name).write_bytes(data)
                    local[name] = digest(data)
                (folder / "checksums.json").write_bytes(encoded(local))
                trials[fleet].append(extract(folder, row, BINARY))
            print("Replayed", fleet, flush=True)
    result = confirm.evaluate(trials)
    require(result == pilot.read(RESULTS / "analysis.json"), "decision")
    trial_rows = []
    block_rows = []
    for f, metrics in trials.items():
        blocks = result["primary"][f]["blocks"]
        included = {b["block"] for b in blocks}
        strict = {b["block"] for b in result["strict"][f]["blocks"]}
        trial_rows.extend(
            {"fleet": f, **t, "included": t["block"] in included} for t in metrics
        )
        block_rows.extend(
            {"fleet": f, **b, "strict": b["block"] in strict} for b in blocks
        )
    for name, rows in (("trials.csv", trial_rows), ("blocks.csv", block_rows)):
        for record, csv_row in zip(rows, read_table(name), strict=True):
            require(
                {k: "" if v is None else str(v) for k, v in record.items()} == csv_row,
                name,
            )
    print(
        result["status"],
        result["joint_wins"],
        "of",
        result["planned"],
        "p =",
        result["one_sided_p"],
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("archive", type=Path)
    parser.add_argument(
        "--pack",
        nargs=3,
        type=Path,
        metavar=("F1", "F2", "F3"),
        help="Maintainers only. Build a new archive from the three original live directories.",
    )
    args = parser.parse_args()
    if args.pack:
        pack(args.pack, args.archive)
    audit(args.archive)
