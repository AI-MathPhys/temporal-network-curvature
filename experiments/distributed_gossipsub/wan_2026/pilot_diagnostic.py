"""Excluded, non-inferential traffic checks on two authenticated pilot VMs."""
from pilot_pair import base, ctl, Path, design, digest, json, write, sys

root = base / "do-pilot-261212"
out = base / "do-diagnostic-261212"
binary = base / "wan-linux"
cfg, rows = design("primary")
spec = json.loads((root / "pilot.json").read_text())
assert spec["worker"] == digest(binary.read_bytes())
assert spec["rows"] == [r for r in rows if r["stage"] in ("F0", "F1")]
subset = [r for r in spec["rows"] if r["stage"] == "F0" or
          (r["stage"] == "F1" and r["replicate"] == 0 and r["val_cap"] == 2)]
assert len(subset) == 7
if sys.argv[1:] == ["first"]:
    out.mkdir(exist_ok=True)
    specfile = out / "design.json"
    planned = {"excluded_from_calibration": True,
          "config": spec["config"], "diagnostic_rows": subset, "worker":spec["worker"]}
    if not specfile.exists():
        write(specfile, planned)
    assert json.loads(specfile.read_text()) == planned and not list(out.glob("diagnostic_*"))
    todo = subset[:1]
elif sys.argv[1:] == ["remaining"]:
    first = json.loads((out / ("diagnostic_" + subset[0]["run_id"]) / "summary.json").read_text())
    assert first["mesh_connected"] and first["cross_site"] and first["counts"]["published"] == 800
    todo = subset[1:]
else:
    raise SystemExit("first or remaining")
dep = ctl.remote("primary", root / "inventory.json", Path.home()/".ssh"/"tnc-pilot-261212",
                 binary, known_hosts=root / "hosts")
for row in todo:
    r = dict(row, run_id="diagnostic_" + row["run_id"])
    print(ctl.trial(out/r["run_id"], spec["config"], r, binary, dep, diagnostic=True), flush=True)
