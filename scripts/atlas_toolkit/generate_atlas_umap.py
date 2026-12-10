#!/usr/bin/env python3
"""Generate the 9-invariant Temporal Network Atlas UMAP embedding and Ward clustering.

Reproduces the cross-domain continuous geometry of the 481 systems (477 Atlas
source families + 4 specialized corpora) using the exact 9 coarse-graining-invariant
structural descriptors (I1..I9), Ward hierarchical clustering (k = 4, 5, 6),
and UMAP (n_neighbors=22, min_dist=0.18, seed=20261124; falls back cleanly to
PCA/TSNE if `umap-learn` is not installed).

Also supports projecting any new `.npz` temporal network shard directly onto
the trained Atlas manifold via `--project-shard`.

Usage:
    python generate_atlas_umap.py \
        --atlas-table ./atlas_data/01_derived_benchmarks/fundamental_invariant_umap_481.csv \
        --output-dir ./umap_out

    # Project a custom anonymized .npz shard onto the 481-system Atlas manifold:
    python generate_atlas_umap.py \
        --atlas-table ./atlas_data/01_derived_benchmarks/fundamental_invariant_umap_481.csv \
        --project-shard ./atlas_data/shards/Animals_and_cells/bio-intervention-rock-hyrax.npz \
        --output-dir ./umap_out
"""
from __future__ import annotations

import argparse
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd
from scipy.cluster.hierarchy import fcluster, linkage
from sklearn.decomposition import PCA
from sklearn.impute import SimpleImputer
from sklearn.metrics import silhouette_score
from sklearn.preprocessing import StandardScaler

sys.path.insert(0, str(Path(__file__).resolve().parent))
from atlas_io import load_atlas_shard
from compute_atlas_features import compute_network_features

INV_COLS = [
    "I1_macro_modulation",
    "I2_participation_entropy",
    "I3_active_core_ratio",
    "I4_hub_dominance",
    "I5_tie_recurrence",
    "I6_neighborhood_breadth",
    "I7_partner_heterogeneity",
    "I8_native_log_arity",
    "I9_native_order_entropy",
]

ARCHETYPE_PALETTE = {
    1: "#7B4F9E",  # Persistent cliques
    2: "#2C7BB6",  # Localized meshes
    3: "#1B9E77",  # Multi-body groups
    4: "#B59A5B",  # Core-periphery
    5: "#C05D63",  # Broadcast stars
}


def fit_embedding(df: pd.DataFrame, method: str = "umap"):
    X_raw = df[INV_COLS].replace([np.inf, -np.inf], np.nan).to_numpy(dtype=float)
    imp = SimpleImputer(strategy="median")
    X_imp = imp.fit_transform(X_raw)
    lo = np.quantile(X_imp, 0.01, axis=0)
    hi = np.quantile(X_imp, 0.99, axis=0)
    X_clip = np.clip(X_imp, lo, hi)
    scaler = StandardScaler()
    X_std = scaler.fit_transform(X_clip)

    # Ward clustering stability across k = 4, 5, 6
    Z = linkage(X_std, method="ward")
    sil_summary = {}
    for k in (4, 5, 6):
        labels = fcluster(Z, k, criterion="maxclust")
        sil_summary[k] = float(silhouette_score(X_std, labels))
    ward5 = fcluster(Z, 5, criterion="maxclust")

    used_method = method
    reducer = None
    if method == "umap":
        try:
            import umap  # type: ignore

            reducer = umap.UMAP(n_neighbors=22, min_dist=0.18, metric="euclidean", random_state=20261124)
            coords = reducer.fit_transform(X_std)
        except ImportError:
            print("[INFO] umap-learn not installed; falling back to 2-D PCA (pip install umap-learn for exact UMAP).")
            used_method = "pca"
            reducer = PCA(n_components=2, random_state=20261124)
            coords = reducer.fit_transform(X_std)
    else:
        reducer = PCA(n_components=2, random_state=20261124)
        coords = reducer.fit_transform(X_std)

    return {
        "coords": coords,
        "ward5": ward5,
        "silhouettes": sil_summary,
        "imputer": imp,
        "lo": lo,
        "hi": hi,
        "scaler": scaler,
        "reducer": reducer,
        "method": used_method,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate Temporal Network Atlas 9-invariant UMAP & Ward regions")
    parser.add_argument("--atlas-table", type=Path, required=True, help="Input CSV containing I1..I9 columns (e.g. fundamental_invariant_umap_481.csv or compute_atlas_features.py output)")
    parser.add_argument("--output-dir", type=Path, required=True, help="Output directory for CSV and figure")
    parser.add_argument("--method", choices=["umap", "pca"], default="umap", help="Embedding algorithm")
    parser.add_argument("--project-shard", type=Path, default=None, help="Optional .npz shard to project onto the Atlas manifold")
    args = parser.parse_args()

    df = pd.read_csv(args.atlas_table)
    missing = [c for c in INV_COLS if c not in df.columns]
    if missing:
        raise ValueError(f"Input table missing required invariant columns: {missing}")

    fit = fit_embedding(df, method=args.method)
    out = df.copy()
    out["embed_x"] = fit["coords"][:, 0]
    out["embed_y"] = fit["coords"][:, 1]
    out["ward5_cluster"] = fit["ward5"]

    args.output_dir.mkdir(parents=True, exist_ok=True)
    csv_out = args.output_dir / f"atlas_embedding_{fit['method']}.csv"
    out.to_csv(csv_out, index=False)

    proj_pt = None
    proj_label = None
    if args.project_shard is not None:
        st = load_atlas_shard(args.project_shard, max_events=150_000)
        if st is None:
            raise ValueError(f"Could not load events from {args.project_shard}")
        feats = compute_network_features(st["time"], st["ptr"], st["flat"], st["n"], fit_iet=False)
        x_new = np.array([[feats.get(c, np.nan) for c in INV_COLS]], dtype=float)
        x_new = fit["scaler"].transform(np.clip(fit["imputer"].transform(x_new), fit["lo"], fit["hi"]))
        proj_pt = fit["reducer"].transform(x_new)[0]
        proj_label = st["dataset_id"]
        print(f"Projected {proj_label} -> ({proj_pt[0]:.3f}, {proj_pt[1]:.3f})")

    # Render clean two-panel summary figure (left: Ward regions; right: spreading contrast if present)
    has_spread = "spread_eff_10mu" in out.columns and out["spread_eff_10mu"].notna().sum() >= 10
    ncols = 2 if has_spread else 1
    fig, axes = plt.subplots(1, ncols, figsize=(5.8 * ncols, 4.8), dpi=220)
    if ncols == 1:
        axes = [axes]

    ax0 = axes[0]
    for cid in sorted(out["ward5_cluster"].unique()):
        sub = out[out["ward5_cluster"] == cid]
        col = ARCHETYPE_PALETTE.get(int(cid), "#64748b")
        lbl = str(sub["archetype_name"].mode().iloc[0]) if "archetype_name" in sub.columns and sub["archetype_name"].notna().any() else f"Ward cluster {cid}"
        ax0.scatter(sub["embed_x"], sub["embed_y"], s=18, alpha=0.85, color=col, edgecolors="white", linewidths=0.3, label=f"{lbl} ({len(sub)})")
    if proj_pt is not None:
        ax0.scatter([proj_pt[0]], [proj_pt[1]], s=110, marker="*", color="#111827", edgecolors="#FACC15", linewidths=1.0, zorder=10, label=f"Projected: {proj_label}")
    ax0.set_title(f"Temporal Network Atlas ({len(out)} systems, {fit['method'].upper()})", fontsize=10, fontweight="bold")
    ax0.set_xlabel(f"{fit['method'].upper()} 1")
    ax0.set_ylabel(f"{fit['method'].upper()} 2")
    ax0.legend(frameon=False, fontsize=7.5, loc="best")
    ax0.spines["top"].set_visible(False)
    ax0.spines["right"].set_visible(False)

    if has_spread:
        ax1 = axes[1]
        bg = out[out["spread_eff_10mu"].isna()]
        fg = out[out["spread_eff_10mu"].notna()]
        ax1.scatter(bg["embed_x"], bg["embed_y"], s=14, color="#CBD5E1", alpha=0.65, label="No 10μ spread est.")
        sc = ax1.scatter(fg["embed_x"], fg["embed_y"], s=24, c=fg["spread_eff_10mu"], cmap="RdBu", vmin=-1.5, vmax=1.5, edgecolors="#1E293B", linewidths=0.25)
        if proj_pt is not None:
            ax1.scatter([proj_pt[0]], [proj_pt[1]], s=110, marker="*", color="#111827", edgecolors="#FACC15", linewidths=1.0, zorder=10)
        cb = fig.colorbar(sc, ax=ax1, fraction=0.046, pad=0.04)
        cb.set_label(r"$\ln(N_{\mathrm{shuf}}/N_{\mathrm{orig}})$ at $D=10\mu$", fontsize=8.5)
        ax1.set_title("Simulated SI Spreading Regime Overlay", fontsize=10, fontweight="bold")
        ax1.set_xlabel(f"{fit['method'].upper()} 1")
        ax1.set_ylabel(f"{fit['method'].upper()} 2")
        ax1.spines["top"].set_visible(False)
        ax1.spines["right"].set_visible(False)

    fig.tight_layout()
    pdf_out = args.output_dir / f"atlas_embedding_{fit['method']}.pdf"
    png_out = args.output_dir / f"atlas_embedding_{fit['method']}.png"
    fig.savefig(pdf_out)
    fig.savefig(png_out, dpi=220)
    plt.close(fig)

    print(f"Ward silhouette scores: {fit['silhouettes']}")
    print(f"Saved embedding CSV -> {csv_out}")
    print(f"Saved embedding plots -> {pdf_out}, {png_out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
