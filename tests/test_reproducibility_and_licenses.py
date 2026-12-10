"""End-to-end reproducibility, license-gate, figure inventory, and path-hygiene tests."""
from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

from temporal_curvature.paths import get_paths


EXPECTED_FIGURES = [
    "fig1_temporal_atlas.pdf",
    "fig2_curvature_principle.pdf",
    "fig3_spreading_crossovers.pdf",
    "fig4_biology_observation.pdf",
    "fig5_prediction_control.pdf",
    "fig1_atlas_overview.pdf",
    "fig2_invariant_umap_atlas.pdf",
    "fig2_multiplicity_phase_diagram.pdf",
    "fig3_quantitative_universality_dstar.pdf",
    "edfig2_perturbation_bio_diagnostics.pdf",
    "fig10_live_testnet_experiment.pdf",
    "fig11_prospective_wild_validation.pdf",
    "fig5_epidemiology_neuro_rg.pdf",
    "edfig5_domain_extensions_compression.pdf",
]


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
    # Downloading without --accept-licenses must exit non-zero without touching network
    res_refuse = _run_py(["-m", "experiments.fetch_data", "--zenodo-record", "12345"], check=False)
    assert res_refuse.returncode != 0
    assert "REFUSED" in res_refuse.stderr


def test_reproduce_core_from_raw_and_40_check_audit():
    res = _run_py(["-m", "experiments.run_suite", "--group", "verify"])
    assert "ALL THREE CORE FINDINGS INDEPENDENTLY REPRODUCED" in res.stdout
    assert "REPRODUCIBILITY AUDIT PASSED: 40/40" in res.stdout


def test_publication_assets_and_zero_personal_path_leaks():
    p = get_paths()
    for fname in EXPECTED_FIGURES:
        fp = p.figures_dir / fname
        assert fp.exists() and fp.stat().st_size > 10_000, f"Missing or empty figure: {fp}"

    pdf = p.repo_root / "manuscript" / "Temporal_Network_Curvature_manuscript.pdf"
    assert pdf.exists() and pdf.stat().st_size > 500_000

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
