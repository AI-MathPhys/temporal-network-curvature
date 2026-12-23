"""End-to-end reproducibility, license-gate, figure inventory, and path-hygiene tests."""
from __future__ import annotations

import csv
import hashlib
import os
import re
import subprocess
import sys
from pathlib import Path

from temporal_curvature.paths import get_paths


def _run_py(args: list[str], check: bool = True) -> subprocess.CompletedProcess:
    p = get_paths()
    env = os.environ.copy()
    py_prefix = f"{p.repo_root}{os.pathsep}{p.repo_root / 'src'}"
    env["PYTHONPATH"] = py_prefix + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    return subprocess.run([sys.executable] + args, cwd=str(p.repo_root), env=env, capture_output=True, text=True, check=check)


def test_cli_self_check():
    res = _run_py(["-m", "temporal_curvature", "--check"])
    assert "Self-check PASSED" in res.stdout


def test_fetch_data_offline_license_gate():
    res_list = _run_py(["-m", "experiments.fetch_data", "--list"])
    assert "stroeymeyt2018" in res_list.stdout
    terms = _run_py(["-m", "experiments.fetch_data", "--licenses"])
    assert "PROJECTION_CREDITS.csv" in terms.stdout
    # Downloading without --accept-licenses must exit non-zero without touching network
    res_refuse = _run_py(["-m", "experiments.fetch_data", "--zenodo-record", "12345"], check=False)
    assert res_refuse.returncode != 0
    assert "REFUSED" in res_refuse.stderr


def test_reproduce_core_from_raw_and_46_check_audit():
    res = _run_py(["-m", "experiments.run_suite", "--group", "verify"])
    assert "ALL THREE CORE FINDINGS INDEPENDENTLY REPRODUCED" in res.stdout
    assert "REPRODUCIBILITY AUDIT PASSED: 46/46" in res.stdout


def test_publication_assets_and_zero_personal_path_leaks():
    p = get_paths()
    with (p.figures_dir / "manifest.csv").open(encoding="utf-8", newline="") as source:
        figures = list(csv.DictReader(source))
    expected = [str(i) for i in range(1, 7)] + [f"S{i}" for i in range(1, 22)]
    assert [row["figure"] for row in figures] == expected
    assert len({row["label"] for row in figures}) == len(expected)
    pages = [int(row["page"]) for row in figures]
    assert pages == sorted(set(pages)) and 1 <= pages[0] <= pages[-1] <= 116
    names = {row["file"] for row in figures}
    assert len(names) == len(expected)
    assert names == {f.name for f in p.figures_dir.glob("*.pdf")}
    index = (p.figures_dir / "README.md").read_text(encoding="utf-8")
    readme = (p.repo_root / "README.md").read_text(encoding="utf-8")
    assert not list(p.figures_dir.glob("*.png"))
    assert readme.count("[![Figure ") == 1
    first = Path(figures[0]["file"])
    assert f'/figures/{first.stem}.png)](figures/{first.name})' in readme
    tex = (p.repo_root / "manuscript" / "figures.tex").read_text(encoding="utf-8")
    assert re.findall(r"\\includegraphics\{([^}]+)\}", tex) == [r["file"] for r in figures]
    assert re.findall(r"\\label\{([^}]+)\}", tex) == [r["label"] for r in figures]
    for row in figures:
        fp = p.figures_dir / row["file"]
        assert re.fullmatch(rf"fig{row['figure']}(_[a-z]+)+\.pdf", fp.name)
        assert row["label"] == "fig:" + fp.stem.removeprefix("fig")
        assert f"| [{row['figure']}]({fp.name}) | {row['page']} |" in index
        assert fp.stat().st_size > 10_000
        assert hashlib.sha256(fp.read_bytes()).hexdigest() == row["sha256"], fp

    pdf = p.repo_root / "manuscript" / "Temporal_Network_Curvature_manuscript.pdf"
    digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
    assert digest in (pdf.parent / "README.md").read_text(encoding="utf-8")

    for fp in p.repo_root.rglob("*"):
        if not fp.is_file() or fp.suffix not in (".py", ".go", ".md", ".toml", ".cff"):
            continue
        if "lean" in fp.parts or "tests" in fp.parts:
            continue
        txt = fp.read_text(encoding="utf-8", errors="ignore")
        for forbidden in ("/usr/local/google", "5ec0a81c-e359-4ad1", "apelissier/tn-atlas", "apelissier/temporal-network"):
            assert forbidden not in txt, f"Leaked personal path {forbidden!r} in {fp}"


def test_standalone_atlas_toolkit_smoke(tmp_path: Path):
    p = get_paths()
    tk = p.repo_root / "scripts" / "atlas_toolkit"
    for fname in (
        "atlas_io.py",
        "compute_atlas_features.py",
        "compute_coarse_graining.py",
        "generate_atlas_umap.py",
        "predict_spreading.py",
        "download_and_unpack.py",
    ):
        assert (tk / fname).exists()

    # Run generate_atlas_umap.py in fast PCA mode directly against bundled data/
    res = subprocess.run(
        [
            sys.executable,
            str(tk / "generate_atlas_umap.py"),
            "--atlas-table",
            str(p.data_dir / "fundamental_invariant_umap_481.csv"),
            "--method",
            "pca",
            "--output-dir",
            str(tmp_path / "umap_pca"),
        ],
        capture_output=True,
        text=True,
        check=True,
    )
    assert (tmp_path / "umap_pca" / "atlas_embedding_pca.csv").exists()
    assert (tmp_path / "umap_pca" / "atlas_embedding_pca.pdf").exists()
    assert "Ward silhouette scores" in res.stdout


def test_atlas_geometry_outputs():
    import json
    import numpy as np
    import pandas as pd

    p = get_paths()
    required_data = [
        "atlas_structural_descriptors.csv",
        "atlas_descriptor_audit.csv",
        "atlas_invariance_116_extended.csv",
        "atlas_embedding_consensus.csv",
        "atlas_region_summary.csv",
        "atlas_clustering_sensitivity.csv",
        "atlas_embedding_sensitivity.csv",
        "atlas_region_stability.csv",
        "atlas_region_domain_composition.csv",
        "atlas_region_dynamical_prediction.csv",
        "atlas_geometry_manifest.json",
        "atlas_neighborhood_graph.npz",
        "atlas_consensus_matrix.npz",
    ]
    for fname in required_data:
        fp = p.data_dir / fname
        assert fp.exists() and fp.stat().st_size > 100, f"Missing or empty geometry export: {fp}"

    emb = pd.read_csv(p.data_dir / "atlas_embedding_consensus.csv")
    assert len(emb) == 481
    assert emb["independent_family"].is_unique
    assert emb["region_id"].nunique() == 9
    assert emb[["umap1", "umap2", "consensus_margin"]].notna().all().all()

    manifest = json.loads((p.data_dir / "atlas_geometry_manifest.json").read_text())
    assert manifest["primary_summary"]["k_regions"] == 9
    assert manifest["stability_summary"]["n_subsamples"] == 200
    assert manifest["stability_summary"]["primary_subsample_ari_mean"] > 0.80

    cons = np.load(p.data_dir / "atlas_consensus_matrix.npz", allow_pickle=False)
    assert cons["consensus_matrix"].shape == (481, 481)
    assert len(cons["independent_family"]) == 481


def test_lean_library_and_statement_map():
    import re

    lean = get_paths().repo_root / "lean"
    assert (lean / "Audit/CurvatureAxiomAudit.lean").is_file()
    _run_py(["lean/scripts/check_lean_placeholders.py"])
    guide = (lean / "README.md").read_text(encoding="utf-8")
    rows = re.findall(r"^\| ([ACEH]\.\d+) ·", guide, re.MULTILINE)
    assert rows == [f"{part}.{n}" for part, count in (("A", 6), ("C", 6), ("E", 1), ("H", 1))
                    for n in range(1, count + 1)]
    for target in re.findall(r"\]\(([^)]+\.lean)\)", guide):
        assert (lean / target).is_file(), target


def test_lean_scan_rejects_holes_and_unreachable_modules():
    import runpy

    lean = get_paths().repo_root / "lean"
    scanner = runpy.run_path(str(lean / "scripts/check_lean_placeholders.py"))
    strip = scanner["strip_comments_and_strings"]
    clean = strip("have h' := h\n/- /- sorry -/ admit -/\nexact? -- sorry\nsorry")
    assert scanner["PLACEHOLDER"].findall(clean) == ["exact?", "sorry"]
    assert scanner["AXIOM_DECL"].search(strip("private axiom extra : False"))
    sources = {lean / "Curvature.lean": "import Curvature.Missing",
               lean / "Curvature/Unused.lean": ""}
    failures = scanner["check_imports"](sources)
    assert any("missing module Curvature.Missing" in msg for msg in failures)
    assert any("Curvature.Unused: unreachable" in msg for msg in failures)
