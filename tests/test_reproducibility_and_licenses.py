"""End-to-end reproducibility, license-gate, figure inventory, and path-hygiene tests."""
from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

from temporal_curvature.paths import get_paths


EXPECTED_FIGURES = [
    "fig1_temporal_atlas.pdf",
    "fig1_temporal_atlas.png",
    "fig2_curvature_principle.pdf",
    "fig3_spreading_crossovers.pdf",
    "fig4_biology_observation.pdf",
    "fig5_prediction_control.pdf",
    "figS1_descriptor_robustness.pdf",
    "figB2_atlas_structural_geometry.pdf",
    "figB3_atlas_timing_and_dynamics.pdf",
    "figS4_response_curvature.pdf",
    "figS5_spreading_robustness.pdf",
    "figS6_biological_validation.pdf",
    "figS7_retrospective_perturbations.pdf",
    "figS8_live_communication.pdf",
    "figS9_prospective_validation.pdf",
    "figS10_observation_effects.pdf",
    "figS11_domain_extensions.pdf",
    "figS12_alt_reference_models.pdf",
    "figS13_songbird_information_diffusion.pdf",
    "figS14_gossipsub_capacity_scaling.pdf",
    "atlas_geometry_diagnostics.pdf",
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


def test_reproduce_core_from_raw_and_46_check_audit():
    res = _run_py(["-m", "experiments.run_suite", "--group", "verify"])
    assert "ALL THREE CORE FINDINGS INDEPENDENTLY REPRODUCED" in res.stdout
    assert "REPRODUCIBILITY AUDIT PASSED: 46/46" in res.stdout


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


def test_atlas_geometry_outputs_and_lean_curvature_integrity():
    import json
    import re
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

    diag_fig = p.figures_dir / "atlas_geometry_diagnostics.pdf"
    assert diag_fig.exists() and diag_fig.stat().st_size > 10_000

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

    lean_dir = p.repo_root / "lean"
    lean_files = [
        lean_dir / "Curvature.lean",
        lean_dir / "Curvature" / "MathlibExt" / "DiscreteCalculus.lean",
        lean_dir / "Curvature" / "MathlibExt" / "BinomialPMF.lean",
        lean_dir / "Curvature" / "MathlibExt" / "ProductBernoulli.lean",
        lean_dir / "Curvature" / "MathlibExt" / "LogSumExp.lean",
        lean_dir / "Curvature" / "MultiplicitySpectrum.lean",
        lean_dir / "Curvature" / "MultiplicityOrdering.lean",
        lean_dir / "Curvature" / "ThresholdCurvature.lean",
        lean_dir / "Curvature" / "TwoHopReachability.lean",
        lean_dir / "Curvature" / "CertifiedBounds.lean",
        lean_dir / "Curvature" / "ObservationContraction.lean",
        lean_dir / "Curvature" / "DomainExtensions.lean",
        lean_dir / "Audit" / "CurvatureAxiomAudit.lean",
    ]
    for lf in lean_files:
        assert lf.exists(), f"Missing Lean Curvature file: {lf}"
        code = re.sub(r"/-[\s\S]*?-/", "", lf.read_text(encoding="utf-8"))
        code = re.sub(r"--.*", "", code)
        assert not re.search(r"\b(?:sorry|admit|axiom)\b", code), f"Forbidden token in {lf}"
