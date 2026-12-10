#!/usr/bin/env python3
"""Reproducible Temporal Network Atlas geometry reconstruction.

Implements the complete descriptor-audit, multi-representation preprocessing,
UMAP fuzzy-neighbourhood-graph Leiden consensus clustering, UMAP sensitivity
analysis, source-data export, and 8-panel diagnostic figure generation.

Reads:
    configs/atlas_geometry.json
    data/fundamental_invariant_umap_481.csv
    data/atlas_v1_catalogue_public.csv (optional enrichment for observation-length audit)
    data/feature_invariance_benchmark.csv

Writes:
    data/atlas_structural_descriptors.csv
    data/atlas_descriptor_audit.csv
    data/atlas_embedding_consensus.csv
    data/atlas_region_summary.csv
    data/atlas_clustering_sensitivity.csv
    data/atlas_embedding_sensitivity.csv
    data/atlas_region_domain_composition.csv
    data/atlas_neighborhood_graph.npz
    data/atlas_consensus_matrix.npz
    data/atlas_geometry_manifest.json
    figures/atlas_geometry_diagnostics.pdf
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import platform
import sys
import time
from pathlib import Path
from typing import Any

import igraph as ig
import leidenalg
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import networkx as nx
import numpy as np
import pandas as pd
import scipy
import scipy.sparse as sp
from scipy.cluster.hierarchy import fcluster, linkage
from scipy.spatial.distance import pdist, squareform
from scipy.stats import pearsonr, spearmanr
import sklearn
from sklearn.linear_model import LinearRegression
from sklearn.manifold import trustworthiness
from sklearn.metrics import adjusted_rand_score, normalized_mutual_info_score, silhouette_score
from sklearn.neighbors import NearestNeighbors
from sklearn.preprocessing import SplineTransformer, StandardScaler
import umap


REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_CFG = REPO_ROOT / "configs" / "atlas_geometry.json"

I_COLS = [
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

DESCRIPTOR_META: dict[str, dict[str, str]] = {
    "I1_macro_modulation": {
        "short": "I1 Macro-modulation",
        "formula": "ln(1 + CV(event counts across 10 equal-width macro bins over [t_min, t_max]))",
        "time_unit_invariant": "Yes (exact)",
        "resolution_robustness": "High at <=2mu (degrades at >=10mu)",
        "sampling_robustness": "High (rho=0.996 at p=0.2)",
        "size_dependence": "Negligible",
        "length_dependence": "High (misses slow cycles on short prefixes)",
        "invariance_reconciliation": "Same estimator as feature_invariance_benchmark (150k-block vs full-stream family median)",
    },
    "I2_participation_entropy": {
        "short": "I2 Participation entropy",
        "formula": "-sum_u p_u ln(p_u) / ln(N_act), p_u = m_u / sum_v m_v",
        "time_unit_invariant": "Yes (exact)",
        "resolution_robustness": "High (exact without bin-merging; rho=0.951 at 2mu)",
        "sampling_robustness": "High (rho=0.989 at p=0.2; mild rare-node dropout)",
        "size_dependence": "Moderate negative",
        "length_dependence": "Moderate (finite-window sampling)",
        "invariance_reconciliation": "Same estimator as feature_invariance_benchmark",
    },
    "I3_active_core_ratio": {
        "short": "I3 Active core ratio",
        "formula": "-ln(sum_u p_u^2) / ln(N_act) (normalized Renyi-2 / Hill-2 log-core)",
        "time_unit_invariant": "Yes (exact)",
        "resolution_robustness": "Very high (rho=0.978 at 2mu)",
        "sampling_robustness": "Very high (rho=0.997 at p=0.2)",
        "size_dependence": "Moderate negative",
        "length_dependence": "Moderate",
        "invariance_reconciliation": "Same estimator as feature_invariance_benchmark",
    },
    "I4_hub_dominance": {
        "short": "I4 Hub dominance",
        "formula": "ln(1 + N_act * max_u p_u) = ln(1 + max_u m_u / mean(m))",
        "time_unit_invariant": "Yes (exact)",
        "resolution_robustness": "Very high (rho=0.990 at 2mu)",
        "sampling_robustness": "Very high (rho=0.995 at p=0.2)",
        "size_dependence": "Strong positive (scales with log N)",
        "length_dependence": "Moderate",
        "invariance_reconciliation": "Same estimator as feature_invariance_benchmark",
    },
    "I5_tie_recurrence": {
        "short": "I5 Tie recurrence",
        "formula": "1 - |E_unique| / E_total (dyad recurrence for pairwise; group recurrence for higher-order)",
        "time_unit_invariant": "Yes (exact)",
        "resolution_robustness": "Moderate-high (exact w/o bin-merging; rho=0.879, drift=0.282 IQR at 2mu w/ deduplication)",
        "sampling_robustness": "Rank-stable (rho=0.983) but downward-biased under thinning (drift=0.323 IQR at p=0.2)",
        "size_dependence": "Strong negative",
        "length_dependence": "Moderate (increases with events per node E/N)",
        "invariance_reconciliation": "MISMATCH RESOLVED: legacy benchmark evaluated I5_macro_split_stability (r=0.319); extended 116-shard audit now benchmarks true I5_tie_recurrence directly",
    },
    "I6_neighborhood_breadth": {
        "short": "I6 Neighbourhood breadth",
        "formula": "ln(1 + median_u(d_eff,u) / (N_act - 1)), d_eff,u = (sum_v q_uv^2)^(-1)",
        "time_unit_invariant": "Yes (exact)",
        "resolution_robustness": "Near-exact (rho=0.999 at 2mu)",
        "sampling_robustness": "High (rho=0.962 at p=0.2)",
        "size_dependence": "Extreme negative (~1/N density scaling; rho=-0.969 with log N)",
        "length_dependence": "Moderate (grows as partners accumulate; rho=0.731 at 0.25T)",
        "invariance_reconciliation": "Same estimator; undefined on 48 raw non-dyadic higher-order records",
    },
    "I7_partner_heterogeneity": {
        "short": "I7 Partner heterogeneity",
        "formula": "ln(1 + CV(d_eff,u)) across active nodes",
        "time_unit_invariant": "Yes (exact)",
        "resolution_robustness": "Very high (rho=0.980 at 2mu)",
        "sampling_robustness": "Very high (rho=0.989 at p=0.2)",
        "size_dependence": "Strong positive",
        "length_dependence": "Low-moderate (rho=0.867 at 0.25T)",
        "invariance_reconciliation": "Same estimator; undefined on 48 raw non-dyadic higher-order records",
    },
    "I8_native_log_arity": {
        "short": "I8 Native log-arity",
        "formula": "ln(mean_e |g_e|) (constant ln 2 for purely dyadic streams)",
        "time_unit_invariant": "Yes (exact)",
        "resolution_robustness": "Exact without bin-merging (rho=1.000); shifts only under participant-union merging (F8)",
        "sampling_robustness": "Population invariant under independent thinning (rho=1.000)",
        "size_dependence": "Negligible",
        "length_dependence": "Negligible (rho=1.000 at 0.25T)",
        "invariance_reconciliation": "Named I8_native_arity in legacy benchmark but already stored as ln(mean_k)",
    },
    "I9_native_order_entropy": {
        "short": "I9 Native order entropy",
        "formula": "-sum_k P(k) ln P(k) over native event cardinalities (0 for purely dyadic streams)",
        "time_unit_invariant": "Yes (exact)",
        "resolution_robustness": "Exact without bin-merging (rho=1.000)",
        "sampling_robustness": "Population invariant under thinning (rho=1.000; finite-sample bias on rare orders)",
        "size_dependence": "Negligible",
        "length_dependence": "Negligible (rho=1.000 at 0.25T)",
        "invariance_reconciliation": "Omitted from legacy feature_invariance_benchmark.csv; now directly audited across all 116 shards",
    },
}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def load_and_freeze_descriptors(data_dir: Path, cfg: dict[str, Any]) -> tuple[pd.DataFrame, pd.DataFrame]:
    """Audit and freeze data/atlas_structural_descriptors.csv & data/atlas_descriptor_audit.csv."""
    raw = pd.read_csv(REPO_ROOT / cfg["input_table"])
    # Stable deterministic ordering keyed by independent_family
    raw = raw.sort_values("independent_family", kind="mergesort").reset_index(drop=True)
    assert raw["independent_family"].is_unique, "independent_family must be unique"

    miss_df = raw[I_COLS].isna()
    raw["missing_any"] = miss_df.any(axis=1)
    raw["missing_count"] = miss_df.sum(axis=1).astype(int)
    raw["missing_pattern"] = miss_df.apply(
        lambda r: ",".join([c.split("_")[0] for c in I_COLS if r[c]]) or "none", axis=1
    )

    def _classify_miss(pat: str) -> str:
        if pat == "none":
            return "complete"
        if pat == "I6,I7":
            return "structurally_undefined_higher_order_dyads"
        if pat == "I2,I3,I4":
            return "uncomputed_node_incidence_metrics"
        return "other_partial"

    raw["missing_mechanism"] = raw["missing_pattern"].map(_classify_miss)

    keep_cols = [
        "independent_family",
        "dataset_id",
        "title",
        "domain",
        "subdomain",
        "clean_domain",
        "nodes",
        "events",
        *I_COLS,
        "missing_any",
        "missing_count",
        "missing_pattern",
        "missing_mechanism",
        "iet_burstiness",
        "iet_cv",
        "simultaneity_fraction",
        "time_resolution_ratio",
        "best_iet_fit",
        "group_S",
        "spread_eff_10mu",
        "pred_S_minus_B",
        "inv_kap_sat_10mu",
        "is_benchmark_highlight",
        "archetype",
        "archetype_name",
    ]
    keep_cols = [c for c in keep_cols if c in raw.columns]
    desc_df = raw[keep_cols].copy()
    desc_df.to_csv(data_dir / "atlas_structural_descriptors.csv", index=False)

    # Join catalogue duration if available for observation-length empirical correlation
    cat_path = data_dir / "atlas_v1_catalogue_public.csv"
    dur_map: dict[str, float] = {}
    if cat_path.exists():
        cat = pd.read_csv(cat_path, usecols=["dataset_id", "duration"], low_memory=False)
        cat["duration"] = pd.to_numeric(cat["duration"], errors="coerce")
        dur_map = cat.dropna(subset=["duration"]).set_index("dataset_id")["duration"].to_dict()

    # Load extended 116-shard benchmark if present (precomputed on raw shards)
    ext_inv_path = data_dir / "atlas_invariance_116_extended.csv"
    ext_inv = pd.read_csv(ext_inv_path).set_index("feature") if ext_inv_path.exists() else None
    leg_inv_path = data_dir / "feature_invariance_benchmark.csv"
    leg_inv = pd.read_csv(leg_inv_path).set_index("feature") if leg_inv_path.exists() else None

    logN = np.log10(raw["nodes"].clip(lower=2).astype(float))
    logE = np.log10(raw["events"].clip(lower=1).astype(float))
    logEN = np.log10((raw["events"].clip(lower=1) / raw["nodes"].clip(lower=1)).astype(float))
    dur_s = raw["dataset_id"].map(dur_map)
    logT = np.log10(dur_s.where(dur_s > 0))

    audit_rows: list[dict[str, Any]] = []
    for c in I_COLS:
        s = raw[c].astype(float)
        m = s.notna()
        r_N = float(pearsonr(s[m], logN[m])[0])
        rho_N = float(spearmanr(s[m], logN[m])[0])
        rho_E = float(spearmanr(s[m], logE[m])[0])
        rho_EN = float(spearmanr(s[m], logEN[m])[0])
        mT = m & logT.notna()
        rho_T = float(spearmanr(s[mT], logT[mT])[0]) if mT.sum() > 20 else float("nan")
        # Linear vs spline R^2 on log10(N)
        ln_m = logN[m].values.reshape(-1, 1)
        y_m = s[m].values
        r2_lin = float(LinearRegression().fit(ln_m, y_m).score(ln_m, y_m))
        sp_tr = SplineTransformer(n_knots=5, degree=3, include_bias=False)
        r2_spl = float(LinearRegression().fit(sp_tr.fit_transform(ln_m), y_m).score(sp_tr.transform(ln_m), y_m))

        rec: dict[str, Any] = {
            "descriptor": c,
            "short_name": DESCRIPTOR_META[c]["short"],
            "formula": DESCRIPTOR_META[c]["formula"],
            "n_observed": int(m.sum()),
            "n_missing": int((~m).sum()),
            "min": float(s.min()),
            "q25": float(s.quantile(0.25)),
            "median": float(s.median()),
            "q75": float(s.quantile(0.75)),
            "max": float(s.max()),
            "skewness": float(s.skew()),
            "pearson_log10_N": r_N,
            "spearman_log10_N": rho_N,
            "r2_linear_log10_N": r2_lin,
            "r2_spline_log10_N": r2_spl,
            "spearman_log10_E": rho_E,
            "spearman_log10_E_per_N": rho_EN,
            "spearman_log10_duration": rho_T,
            "time_unit_invariant": DESCRIPTOR_META[c]["time_unit_invariant"],
            "resolution_robustness": DESCRIPTOR_META[c]["resolution_robustness"],
            "sampling_robustness": DESCRIPTOR_META[c]["sampling_robustness"],
            "size_dependence": DESCRIPTOR_META[c]["size_dependence"],
            "length_dependence": DESCRIPTOR_META[c]["length_dependence"],
            "invariance_reconciliation": DESCRIPTOR_META[c]["invariance_reconciliation"],
        }
        if ext_inv is not None and c in ext_inv.index:
            for col in ["rho_bin_2mu", "dr_bin_2mu", "rho_thin_p0.2", "dr_thin_p0.2", "rho_trunc_0.5T", "rho_trunc_0.25T"]:
                if col in ext_inv.columns:
                    rec[col] = float(ext_inv.loc[c, col])
        elif leg_inv is not None and c in leg_inv.index:
            rec["rho_bin_2mu"] = float(leg_inv.loc[c, "rho_bin_2mu"])
            rec["dr_bin_2mu"] = float(leg_inv.loc[c, "drift_bin_2mu"])
            rec["rho_thin_p0.2"] = float(leg_inv.loc[c, "rho_thin_p0.2"])
            rec["dr_thin_p0.2"] = float(leg_inv.loc[c, "drift_thin_p0.2"])
        audit_rows.append(rec)

    audit_df = pd.DataFrame(audit_rows)
    audit_df.to_csv(data_dir / "atlas_descriptor_audit.csv", index=False)
    return raw, audit_df


def build_representation(
    frame: pd.DataFrame,
    rep_name: str,
    fit_frame: pd.DataFrame | None = None,
) -> tuple[np.ndarray, dict[str, Any]]:
    """Construct standardized feature matrix X for Representation A, B, C_size_spline, or C_size_linear.

    When fit_frame is provided (for strict out-of-sample CV), all medians, scalers,
    and size regressions are fit ONLY on fit_frame and then applied to frame.
    """
    ref = frame if fit_frame is None else fit_frame
    meta: dict[str, Any] = {"representation": rep_name}

    if rep_name == "A_original":
        X_ref = ref[I_COLS].astype(float).copy()
        X_tgt = frame[I_COLS].astype(float).copy()
        medians = {c: float(X_ref[c].median()) for c in I_COLS}
        for c in I_COLS:
            X_ref[c] = X_ref[c].fillna(medians[c])
            X_tgt[c] = X_tgt[c].fillna(medians[c])
        scaler = StandardScaler().fit(X_ref.values)
        X_out = scaler.transform(X_tgt.values).astype(np.float32)
        meta["medians"] = medians
        return X_out, meta

    if rep_name == "B_transformed":
        def _tf(f: pd.DataFrame) -> pd.DataFrame:
            x = f[I_COLS].astype(float).copy()
            x["I6_neighborhood_breadth"] = np.log(x["I6_neighborhood_breadth"].clip(lower=0.0) + 1e-6)
            x["I8_native_log_arity"] = np.log1p((x["I8_native_log_arity"] - math.log(2.0)).clip(lower=0.0))
            x["I9_native_order_entropy"] = np.log1p(x["I9_native_order_entropy"].clip(lower=0.0))
            return x

        X_ref = _tf(ref)
        X_tgt = _tf(frame)
        medians = {c: float(X_ref[c].median()) for c in I_COLS}
        for c in I_COLS:
            X_ref[c] = X_ref[c].fillna(medians[c])
            X_tgt[c] = X_tgt[c].fillna(medians[c])
        scaler = StandardScaler().fit(X_ref.values)
        X_out = scaler.transform(X_tgt.values).astype(np.float32)
        meta["medians"] = medians
        return X_out, meta

    if rep_name in ("C_size_spline", "C_size_linear"):
        nonlinear = rep_name == "C_size_spline"
        logN_ref = np.log10(ref["nodes"].clip(lower=2).astype(float).values).reshape(-1, 1)
        logN_tgt = np.log10(frame["nodes"].clip(lower=2).astype(float).values).reshape(-1, 1)
        R_ref = np.zeros((len(ref), len(I_COLS)), dtype=np.float64)
        R_tgt = np.zeros((len(frame), len(I_COLS)), dtype=np.float64)
        r2s: dict[str, float] = {}
        for j, c in enumerate(I_COLS):
            y_ref = ref[c].astype(float).values
            y_tgt = frame[c].astype(float).values
            m = np.isfinite(y_ref)
            if nonlinear:
                sp_tr = SplineTransformer(n_knots=5, degree=3, include_bias=False, extrapolation="linear")
                Z_ref = sp_tr.fit_transform(logN_ref[m])
                reg = LinearRegression().fit(Z_ref, y_ref[m])
                pred_ref = reg.predict(sp_tr.transform(logN_ref))
                pred_tgt = reg.predict(sp_tr.transform(logN_tgt))
                r2s[c] = float(reg.score(Z_ref, y_ref[m]))
            else:
                reg = LinearRegression().fit(logN_ref[m], y_ref[m])
                pred_ref = reg.predict(logN_ref)
                pred_tgt = reg.predict(logN_tgt)
                r2s[c] = float(reg.score(logN_ref[m], y_ref[m]))
            res_ref = y_ref - pred_ref
            med = float(np.nanmedian(res_ref))
            R_ref[:, j] = np.where(np.isfinite(res_ref), res_ref, med)
            res_tgt = y_tgt - pred_tgt
            R_tgt[:, j] = np.where(np.isfinite(res_tgt), res_tgt, med)
        scaler = StandardScaler().fit(R_ref)
        X_out = scaler.transform(R_tgt).astype(np.float32)
        meta["size_r2"] = r2s
        return X_out, meta

    raise ValueError(f"Unknown representation: {rep_name}")


def build_fuzzy_graph(X: np.ndarray, n_neighbors: int, seed: int = 2026) -> sp.csr_matrix:
    """Build UMAP fuzzy simplicial set weighted adjacency matrix directly from X."""
    G_csr, _, _ = umap.umap_.fuzzy_simplicial_set(
        X.astype(np.float32),
        n_neighbors=n_neighbors,
        random_state=np.random.RandomState(seed),
        metric="euclidean",
    )
    G = G_csr.tocsr()
    G.setdiag(0.0)
    G.eliminate_zeros()
    return G


def build_locally_scaled_knn_graph(X: np.ndarray, n_neighbors: int, local_scale_k: int = 7) -> sp.csr_matrix:
    """Independently defined locally scaled Gaussian k-NN graph (Zelnik-Manor & Perona, 2004)."""
    n = X.shape[0]
    k_use = min(n_neighbors + 1, n)
    nn = NearestNeighbors(n_neighbors=k_use, metric="euclidean", algorithm="brute").fit(X)
    dists, idxs = nn.kneighbors(X)
    # Local scale sigma_i = distance to local_scale_k-th non-self neighbour
    sk = min(local_scale_k, k_use - 1)
    sigma = np.maximum(dists[:, sk], 1e-6)
    rows, cols, vals = [], [], []
    for i in range(n):
        for pos in range(1, k_use):
            j = int(idxs[i, pos])
            d_ij = float(dists[i, pos])
            w = math.exp(-(d_ij * d_ij) / (sigma[i] * sigma[j]))
            rows.append(i)
            cols.append(j)
            vals.append(w)
    A = sp.csr_matrix((vals, (rows, cols)), shape=(n, n), dtype=np.float64)
    # Fuzzy union symmetrization W_sym = A + A^T - A * A^T
    A_sym = (A + A.T - A.multiply(A.T)).tocsr()
    A_sym.setdiag(0.0)
    A_sym.eliminate_zeros()
    return A_sym


def csr_to_igraph(G: sp.csr_matrix) -> ig.Graph:
    coo = G.tocoo()
    mask = coo.row < coo.col
    edges = list(zip(coo.row[mask].tolist(), coo.col[mask].tolist()))
    g = ig.Graph(n=G.shape[0], edges=edges, directed=False)
    g.es["weight"] = coo.data[mask].astype(float).tolist()
    return g


def csr_to_nx(G: sp.csr_matrix) -> nx.Graph:
    coo = G.tocoo()
    mask = coo.row < coo.col
    gnx = nx.Graph()
    gnx.add_nodes_from(range(G.shape[0]))
    for u, v, w in zip(coo.row[mask].tolist(), coo.col[mask].tolist(), coo.data[mask].astype(float).tolist()):
        gnx.add_edge(u, v, weight=w)
    return gnx


def run_consensus_clustering(
    X: np.ndarray,
    ks: list[int],
    resolutions: list[float],
    n_seeds: int,
    base_seed: int = 2026,
    graph_type: str = "umap_fuzzy",
    algorithm: str = "leiden",
    precomputed_graphs: dict[int, sp.csr_matrix] | None = None,
) -> tuple[np.ndarray, np.ndarray, dict[int, sp.csr_matrix], dict[tuple[int, float], np.ndarray]]:
    """Run weighted community detection across (k, resolution, seed) and aggregate co-assignment matrix."""
    n = X.shape[0]
    C = np.zeros((n, n), dtype=np.float64)
    runs = 0
    graphs: dict[int, sp.csr_matrix] = {}
    cell_C: dict[tuple[int, float], np.ndarray] = {}

    for k in ks:
        if precomputed_graphs is not None and k in precomputed_graphs:
            G = precomputed_graphs[k]
        elif graph_type == "umap_fuzzy":
            G = build_fuzzy_graph(X, k, seed=base_seed)
        elif graph_type == "locally_scaled":
            G = build_locally_scaled_knn_graph(X, k)
        else:
            raise ValueError(graph_type)
        graphs[k] = G
        g_ig = csr_to_igraph(G) if algorithm == "leiden" else None
        g_nx = csr_to_nx(G) if algorithm == "louvain" else None

        for r in resolutions:
            C_cell = np.zeros((n, n), dtype=np.float64)
            for s in range(n_seeds):
                seed = base_seed + s * 101 + k * 7 + int(round(r * 100))
                if algorithm == "leiden":
                    part = leidenalg.find_partition(
                        g_ig,
                        leidenalg.RBConfigurationVertexPartition,
                        weights="weight",
                        resolution_parameter=r,
                        seed=seed,
                    )
                    mem = np.asarray(part.membership, dtype=np.int32)
                elif algorithm == "louvain":
                    comms = nx.community.louvain_communities(g_nx, weight="weight", resolution=r, seed=seed)
                    mem = np.empty(n, dtype=np.int32)
                    for cid, nodes in enumerate(comms):
                        for u in nodes:
                            mem[u] = cid
                else:
                    raise ValueError(algorithm)
                co = (mem[:, None] == mem[None, :]).astype(np.float64)
                C += co
                C_cell += co
                runs += 1
            cell_C[(k, r)] = C_cell / n_seeds

    C /= runs
    D = np.clip(1.0 - C, 0.0, 1.0)
    np.fill_diagonal(D, 0.0)
    Z = linkage(squareform(D), method="average")
    return C, Z, graphs, cell_C


def compute_consensus_margins(C: np.ndarray, labels: np.ndarray) -> np.ndarray:
    """s_i = mean_{j in own, j != i} C_{ij} - max_{c != z_i} mean_{j in c} C_{ij}."""
    n = len(labels)
    uniq = np.unique(labels)
    margins = np.zeros(n, dtype=np.float64)
    idx_by_c = {c: np.where(labels == c)[0] for c in uniq}
    for i in range(n):
        ci = labels[i]
        own = idx_by_c[ci]
        if len(own) > 1:
            own_mean = (float(C[i, own].sum()) - float(C[i, i])) / (len(own) - 1)
        else:
            own_mean = 1.0
        best_other = max(float(C[i, idx_by_c[c]].mean()) for c in uniq if c != ci)
        margins[i] = own_mean - best_other
    return margins


def compute_weighted_conductance(G: sp.csr_matrix, labels: np.ndarray) -> tuple[float, dict[int, float]]:
    """Size-weighted mean and per-region conductance phi(S) = cut(S, ~S) / min(vol(S), vol(~S))."""
    deg = np.asarray(G.sum(axis=1)).ravel()
    total_vol = float(deg.sum())
    uniq = np.unique(labels)
    conds: dict[int, float] = {}
    sizes: dict[int, int] = {}
    for c in uniq:
        mask = labels == c
        sizes[int(c)] = int(mask.sum())
        vol_s = float(deg[mask].sum())
        vol_comp = total_vol - vol_s
        denom = min(vol_s, vol_comp)
        if denom <= 0:
            conds[int(c)] = 1.0
            continue
        sub = G[mask][:, mask]
        vol_in = float(sub.sum())
        cut = max(vol_s - vol_in, 0.0)
        conds[int(c)] = cut / denom
    w_mean = float(sum(conds[int(c)] * sizes[int(c)] for c in uniq) / len(labels))
    return w_mean, conds


def compute_knn_label_agreement(X: np.ndarray, labels: np.ndarray, k: int = 15) -> float:
    nn = NearestNeighbors(n_neighbors=min(k + 1, len(X)), metric="euclidean").fit(X)
    _, idxs = nn.kneighbors(X)
    nbrs = idxs[:, 1:]
    return float(np.mean(labels[nbrs] == labels[:, None]))


def evaluate_partition(
    X: np.ndarray,
    emb: np.ndarray,
    G_primary: sp.csr_matrix,
    C: np.ndarray | None,
    labels: np.ndarray,
    domains: pd.Series,
    logN: np.ndarray,
    uncertain_thresh: float = 0.25,
) -> dict[str, Any]:
    """Compute all Section 5 quality criteria for a candidate partition."""
    uniq = np.unique(labels)
    K = len(uniq)
    sizes = np.array([int(np.sum(labels == c)) for c in uniq])
    feat_sil = float(silhouette_score(X, labels)) if 1 < K < len(X) else float("nan")
    umap_sil = float(silhouette_score(emb, labels)) if 1 < K < len(X) else float("nan")
    g_ig = csr_to_igraph(G_primary)
    # Remap labels to 0..K-1 for igraph
    remap = {int(c): idx for idx, c in enumerate(uniq)}
    lbl0 = [remap[int(x)] for x in labels]
    mod = float(g_ig.modularity(lbl0, weights="weight"))
    cond, _ = compute_weighted_conductance(G_primary, labels)
    knn9 = compute_knn_label_agreement(X, labels, k=15)
    knn2 = compute_knn_label_agreement(emb, labels, k=15)

    if C is not None:
        margins = compute_consensus_margins(C, labels)
        med_margin = float(np.median(margins))
        mean_margin = float(np.mean(margins))
        frac_unc = float(np.mean(margins < uncertain_thresh))
    else:
        med_margin = mean_margin = frac_unc = float("nan")

    # Weighted domain entropy across regions
    hs = []
    for c in uniq:
        vc = domains[labels == c].value_counts(normalize=True)
        hs.append(float(-(vc * np.log(vc)).sum()))
    dom_h = float(np.average(hs, weights=sizes))
    dom_nmi = float(normalized_mutual_info_score(domains.astype(str), labels))
    dom_ari = float(adjusted_rand_score(domains.astype(str), labels))

    # Network size variance explained (eta^2 of log10 N)
    ss_tot = float(np.sum((logN - logN.mean()) ** 2))
    ss_bet = float(sum(np.sum(labels == c) * (logN[labels == c].mean() - logN.mean()) ** 2 for c in uniq))
    eta2_logN = ss_bet / ss_tot if ss_tot > 0 else float("nan")

    return {
        "k_regions": int(K),
        "feature_silhouette": feat_sil,
        "graph_modularity": mod,
        "graph_conductance": cond,
        "umap_silhouette": umap_sil,
        "knn9d_agreement": knn9,
        "knn2d_agreement": knn2,
        "median_consensus_margin": med_margin,
        "mean_consensus_margin": mean_margin,
        "frac_uncertain_lt025": frac_unc,
        "weighted_domain_entropy": dom_h,
        "domain_nmi": dom_nmi,
        "domain_ari": dom_ari,
        "log10_nodes_eta2": eta2_logN,
        "min_region_size": int(sizes.min()),
        "max_region_size": int(sizes.max()),
    }


def assign_ordered_region_names(
    df: pd.DataFrame,
    raw_labels: np.ndarray,
) -> tuple[np.ndarray, dict[int, str], dict[int, str]]:
    """Order regions deterministically from highest suppression / recurrence to strongest acceleration / exploration
    and assign transparent, data-driven descriptive names from observed feature medians."""
    K = len(np.unique(raw_labels))
    stats_list = []
    for c in np.unique(raw_labels):
        sub = df[raw_labels == c]
        sp_vals = sub["spread_eff_10mu"].dropna()
        med_sp = float(sp_vals.median()) if len(sp_vals) > 0 else 0.0
        stats_list.append({
            "raw_c": int(c),
            "n": len(sub),
            "med_sp": med_sp,
            "I1": float(sub["I1_macro_modulation"].median()),
            "I2": float(sub["I2_participation_entropy"].median()),
            "I4": float(sub["I4_hub_dominance"].median()),
            "I5": float(sub["I5_tie_recurrence"].median()),
            "I6": float(sub["I6_neighborhood_breadth"].median()),
            "I7": float(sub["I7_partner_heterogeneity"].median()),
            "I8": float(sub["I8_native_log_arity"].median()),
            "I9": float(sub["I9_native_order_entropy"].median()),
            "medN": float(sub["nodes"].median()),
        })

    # Sort descending by median spreading contrast (suppression -> acceleration), tie-breaking by I5 descending
    stats_list.sort(key=lambda d: (-d["med_sp"], -d["I5"], d["I4"]))

    new_labels = np.empty_like(raw_labels)
    id_to_name: dict[int, str] = {}
    id_to_short: dict[int, str] = {}
    used_names: set[str] = set()

    for new_id, st in enumerate(stats_list, start=1):
        new_labels[raw_labels == st["raw_c"]] = new_id
        # Derive descriptive name purely from structural medians
        if st["I8"] > 0.90 or st["I9"] > 0.50:
            base = "Higher-order collectives"
            short = "Higher-order"
        elif st["I6"] > 0.20 and st["I5"] > 0.80:
            base = "Persistent dense cliques"
            short = "Dense cliques"
        elif st["I5"] > 0.70 and st["I4"] < 3.5:
            base = "Recurrent localized meshes"
            short = "Recurrent meshes"
        elif st["I4"] > 9.0 and st["I7"] > 3.5:
            base = "Extreme broadcast stars"
            short = "Broadcast stars"
        elif st["I5"] >= 0.35 and st["I4"] >= 4.0 and st["I1"] < 0.60:
            base = "Steady recurrent core-periphery"
            short = "Steady core-periph."
        elif st["I5"] >= 0.30 and st["I4"] >= 6.0:
            base = "Modulated hub core-periphery"
            short = "Mod. hub core-periph."
        elif st["I5"] < 0.25 and st["I4"] < 4.5:
            base = "Exploratory localized meshes"
            short = "Exploratory meshes"
        elif st["I5"] < 0.10 and st["I1"] >= 0.85:
            base = "Modulated exploratory web-scale"
            short = "Mod. exploratory"
        elif st["I5"] < 0.10:
            base = "Steady exploratory web-scale"
            short = "Steady exploratory"
        else:
            base = f"Transitional structural regime {new_id}"
            short = f"Regime {new_id}"

        if base in used_names:
            base = f"{base} ({new_id})"
            short = f"{short} {new_id}"
        used_names.add(base)
        id_to_name[new_id] = base
        id_to_short[new_id] = short

    return new_labels, id_to_name, id_to_short


def run_umap_sensitivity(
    X: np.ndarray,
    labels: np.ndarray,
    cfg: dict[str, Any],
) -> pd.DataFrame:
    """Evaluate UMAP trustworthiness, k-NN preservation, and cluster coherence across parameter sweeps."""
    ucfg = cfg["umap"]
    p = ucfg["primary"]
    sens = ucfg["sensitivity"]

    # Reference 9D 30-NN for neighbourhood preservation
    k_eval = 30
    nn9 = NearestNeighbors(n_neighbors=k_eval + 1, metric="euclidean").fit(X)
    nbrs9 = nn9.kneighbors(X, return_distance=False)[:, 1:]

    def _eval_one(tag: str, n_nb: int, md: float, met: str, seed: int) -> dict[str, Any]:
        red = umap.UMAP(
            n_components=2,
            n_neighbors=n_nb,
            min_dist=md,
            metric=met,
            init="spectral",
            random_state=seed,
            n_jobs=1,
        )
        emb = red.fit_transform(X)
        tw15 = float(trustworthiness(X, emb, n_neighbors=15, metric="euclidean"))
        tw30 = float(trustworthiness(X, emb, n_neighbors=30, metric="euclidean"))
        nn2 = NearestNeighbors(n_neighbors=k_eval + 1, metric="euclidean").fit(emb)
        nbrs2 = nn2.kneighbors(emb, return_distance=False)[:, 1:]
        overlap = float(np.mean([len(set(nbrs9[i]) & set(nbrs2[i])) / k_eval for i in range(len(X))]))
        usil = float(silhouette_score(emb, labels))
        agr2 = compute_knn_label_agreement(emb, labels, k=15)
        # Pairwise distance rank correlation (Spearman) on 481x481 upper triangle
        d9 = pdist(X, metric="euclidean")
        d2 = pdist(emb, metric="euclidean")
        global_rho = float(spearmanr(d9, d2).statistic)
        return {
            "sweep_axis": tag,
            "n_neighbors": n_nb,
            "min_dist": md,
            "metric": met,
            "random_state": seed,
            "trustworthiness_k15": tw15,
            "trustworthiness_k30": tw30,
            "knn30_overlap_preservation": overlap,
            "global_distance_spearman": global_rho,
            "umap_silhouette": usil,
            "umap_knn15_label_agreement": agr2,
        }

    rows: list[dict[str, Any]] = []
    # Primary reference
    rows.append(_eval_one("primary", p["n_neighbors"], p["min_dist"], p["metric"], p["random_state"]))
    # n_neighbors sweep
    for nb in sens["n_neighbors"]:
        if nb == p["n_neighbors"]:
            continue
        rows.append(_eval_one("n_neighbors_sweep", nb, p["min_dist"], p["metric"], p["random_state"]))
    # min_dist sweep
    for md in sens["min_dist"]:
        if abs(md - p["min_dist"]) < 1e-9:
            continue
        rows.append(_eval_one("min_dist_sweep", p["n_neighbors"], md, p["metric"], p["random_state"]))
    # random_state sweep (10 seeds)
    for sd in sens["random_states"]:
        if sd == p["random_state"]:
            continue
        rows.append(_eval_one("seed_sweep", p["n_neighbors"], p["min_dist"], p["metric"], sd))
    # metric sweep
    for met in sens["metrics"]:
        if met == p["metric"]:
            continue
        rows.append(_eval_one("metric_sweep", p["n_neighbors"], p["min_dist"], met, p["random_state"]))

    return pd.DataFrame(rows)


def plot_diagnostic_figure(
    df_out: pd.DataFrame,
    emb_B: np.ndarray,
    lbl_B: np.ndarray,
    emb_C: np.ndarray,
    lbl_C: np.ndarray,
    C_primary: np.ndarray,
    X_primary: np.ndarray,
    id_to_short: dict[int, str],
    out_pdf: Path,
) -> None:
    """Generate the 8-panel comprehensive diagnostic figure (Section 11, Panels a-h)."""
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.size": 8,
        "axes.titlesize": 9,
        "axes.labelsize": 8,
        "xtick.labelsize": 7,
        "ytick.labelsize": 7,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig, axes = plt.subplots(2, 4, figsize=(16.5, 8.2), constrained_layout=True)
    cmap_cat = plt.get_cmap("tab10")
    K = int(df_out["region_id"].max())

    # Panel a: Original representation (consensus regions on new UMAP)
    ax = axes[0, 0]
    for r in range(1, K + 1):
        sub = df_out[df_out["region_id"] == r]
        ax.scatter(
            sub["umap1"], sub["umap2"], s=14, alpha=0.85,
            color=cmap_cat((r - 1) % 10), edgecolors="none",
            label=f"R{r}: {id_to_short[r]} ({len(sub)})",
        )
        # Region centroid label
        ax.text(
            sub["umap1"].median(), sub["umap2"].median(), f"R{r}",
            fontsize=7.5, fontweight="bold", ha="center", va="center",
            bbox=dict(boxstyle="round,pad=0.15", fc="white", ec="0.4", alpha=0.78, lw=0.6),
        )
    ax.set_title("a  Original rep. (A): 9 consensus regions", loc="left", fontweight="bold")
    ax.set_xlabel("UMAP 1")
    ax.set_ylabel("UMAP 2")
    ax.legend(fontsize=6.0, frameon=True, framealpha=0.88, ncol=1, loc="upper right", handletextpad=0.3, borderpad=0.3)

    # Panel b: Transformed features (Rep B)
    ax = axes[0, 1]
    for c in np.unique(lbl_B):
        m = lbl_B == c
        ax.scatter(emb_B[m, 0], emb_B[m, 1], s=14, alpha=0.82, color=cmap_cat(int(c) % 10), edgecolors="none")
    ax.set_title("b  Transformed rep. (B): log-scaled skewed", loc="left", fontweight="bold")
    ax.set_xlabel("UMAP 1 (Rep B)")
    ax.set_ylabel("UMAP 2 (Rep B)")

    # Panel c: Size-adjusted representation (Rep C spline)
    ax = axes[0, 2]
    for c in np.unique(lbl_C):
        m = lbl_C == c
        ax.scatter(emb_C[m, 0], emb_C[m, 1], s=14, alpha=0.82, color=cmap_cat(int(c) % 10), edgecolors="none")
    ax.set_title("c  Size-adjusted rep. (C): spline log(N) resid.", loc="left", fontweight="bold")
    ax.set_xlabel("UMAP 1 (Rep C)")
    ax.set_ylabel("UMAP 2 (Rep C)")

    # Panel d: Network size continuous scale on primary UMAP
    ax = axes[0, 3]
    sc = ax.scatter(
        df_out["umap1"], df_out["umap2"],
        c=np.log10(df_out["nodes"].clip(lower=2)), cmap="viridis",
        s=15, alpha=0.88, edgecolors="none",
    )
    cb = fig.colorbar(sc, ax=ax, fraction=0.046, pad=0.03)
    cb.set_label(r"$\log_{10} N$")
    ax.set_title("d  Network size gradient", loc="left", fontweight="bold")
    ax.set_xlabel("UMAP 1")
    ax.set_ylabel("UMAP 2")

    # Panel e: Tie recurrence (I5) continuous scale on primary UMAP
    ax = axes[1, 0]
    sc = ax.scatter(
        df_out["umap1"], df_out["umap2"],
        c=df_out["I5_tie_recurrence"], cmap="plasma",
        vmin=0.0, vmax=1.0, s=15, alpha=0.88, edgecolors="none",
    )
    cb = fig.colorbar(sc, ax=ax, fraction=0.046, pad=0.03)
    cb.set_label(r"Tie recurrence ($I_5$)")
    ax.set_title("e  Partner tie recurrence ($I_5$)", loc="left", fontweight="bold")
    ax.set_xlabel("UMAP 1")
    ax.set_ylabel("UMAP 2")

    # Panel f: Spreading contrast Delta_sp on primary UMAP
    ax = axes[1, 1]
    bg = df_out[df_out["spread_eff_10mu"].isna()]
    fg = df_out[df_out["spread_eff_10mu"].notna()]
    ax.scatter(bg["umap1"], bg["umap2"], s=10, color="#d9d9d9", alpha=0.7, edgecolors="none", zorder=1)
    vlim = float(np.nanpercentile(np.abs(fg["spread_eff_10mu"]), 95))
    vlim = max(vlim, 1.0)
    sc = ax.scatter(
        fg["umap1"], fg["umap2"],
        c=fg["spread_eff_10mu"], cmap="RdBu", vmin=-vlim, vmax=vlim,
        s=22, alpha=0.92, edgecolors="0.2", linewidths=0.25, zorder=2,
    )
    cb = fig.colorbar(sc, ax=ax, fraction=0.046, pad=0.03)
    cb.set_label(r"$\Delta_{\mathrm{sp}} = \ln(N_{\mathrm{shuf}}/N_{\mathrm{orig}})$")
    ax.set_title(f"f  Spreading shift ($n={len(fg)}$ families)", loc="left", fontweight="bold")
    ax.set_xlabel("UMAP 1")
    ax.set_ylabel("UMAP 2")

    # Panel g: Co-assignment consensus matrix sorted by region & margin
    ax = axes[1, 2]
    order = np.lexsort((-df_out["consensus_margin"].values, df_out["region_id"].values))
    C_ord = C_primary[np.ix_(order, order)]
    im = ax.imshow(C_ord, cmap="magma_r", vmin=0.0, vmax=1.0, aspect="auto", interpolation="nearest")
    # Draw region boundaries
    r_ord = df_out["region_id"].values[order]
    bounds = np.where(np.diff(r_ord) != 0)[0] + 0.5
    for b in bounds:
        ax.axhline(b, color="#00b4d8", lw=0.6, alpha=0.8)
        ax.axvline(b, color="#00b4d8", lw=0.6, alpha=0.8)
    cb = fig.colorbar(im, ax=ax, fraction=0.046, pad=0.03)
    cb.set_label("Co-assignment $C_{ij}$")
    ax.set_title("g  Consensus co-assignment matrix", loc="left", fontweight="bold")
    ax.set_xlabel("Systems (sorted by region)")
    ax.set_ylabel("Systems (sorted by region)")

    # Panel h: Region standardized feature profiles heatmap (z-score medians)
    ax = axes[1, 3]
    Z_df = pd.DataFrame(X_primary, columns=[c.split("_")[0] for c in I_COLS])
    Z_df["region_id"] = df_out["region_id"].values
    prof = Z_df.groupby("region_id").median()
    im = ax.imshow(prof.values, cmap="coolwarm", vmin=-2.0, vmax=2.0, aspect="auto")
    ax.set_xticks(range(len(I_COLS)))
    ax.set_xticklabels([c.split("_")[0] for c in I_COLS], rotation=35, ha="right")
    ax.set_yticks(range(K))
    ax.set_yticklabels([f"R{r} ({id_to_short[r]})" for r in range(1, K + 1)], fontsize=6.5)
    for i in range(K):
        for j in range(len(I_COLS)):
            val = prof.values[i, j]
            ax.text(j, i, f"{val:+.1f}", ha="center", va="center", fontsize=5.8,
                    color="white" if abs(val) > 1.25 else "black")
    cb = fig.colorbar(im, ax=ax, fraction=0.046, pad=0.03)
    cb.set_label("Median z-score")
    ax.set_title("h  Region structural profiles", loc="left", fontweight="bold")

    out_pdf.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_pdf, dpi=220)
    plt.close(fig)


def main() -> int:
    parser = argparse.ArgumentParser(description="Reconstruct Temporal Network Atlas geometry")
    parser.add_argument("--config", type=Path, default=DEFAULT_CFG)
    parser.add_argument("--data-dir", type=Path, default=REPO_ROOT / "data")
    parser.add_argument("--figures-dir", type=Path, default=REPO_ROOT / "figures")
    args = parser.parse_args()

    t0 = time.time()
    cfg = json.loads(args.config.read_text(encoding="utf-8"))
    data_dir = args.data_dir
    data_dir.mkdir(parents=True, exist_ok=True)

    print("=== Step 1: Auditing and freezing structural descriptors ===", flush=True)
    df, audit_df = load_and_freeze_descriptors(data_dir, cfg)
    logN = np.log10(df["nodes"].clip(lower=2).astype(float).values)
    print(f"Frozen {len(df)} systems ({df['missing_any'].sum()} with missing descriptors: "
          f"{df['missing_mechanism'].value_counts().to_dict()})", flush=True)

    print("\n=== Step 2: Building structural representations A, B, C_spline, C_linear ===", flush=True)
    reps: dict[str, tuple[np.ndarray, dict[str, Any]]] = {}
    for rname in ["A_original", "B_transformed", "C_size_spline", "C_size_linear"]:
        reps[rname] = build_representation(df, rname)

    gcfg = cfg["graph_clustering"]
    ucfg = cfg["umap"]["primary"]
    ks = gcfg["k_grid"]
    res_grid = gcfg["resolution_grid"]
    n_seeds = gcfg["n_seeds"]
    base_seed = gcfg["base_seed"]
    K_grid = gcfg["candidate_k_regions"]
    primary_rep = cfg["representations"]["primary"]
    primary_K = gcfg["primary_k_regions"]

    print("\n=== Step 3-4: UMAP fuzzy-graph Leiden consensus across A, B, C & sensitivities ===", flush=True)
    # Fit primary UMAP first so primary k=30 graph is literally reducer.graph_
    X_prim = reps[primary_rep][0]
    reducer_prim = umap.UMAP(
        n_components=ucfg["n_components"],
        n_neighbors=ucfg["n_neighbors"],
        min_dist=ucfg["min_dist"],
        metric=ucfg["metric"],
        init=ucfg["init"],
        random_state=ucfg["random_state"],
        n_jobs=ucfg["n_jobs"],
    )
    emb_prim = reducer_prim.fit_transform(X_prim)
    G_prim_k30 = reducer_prim.graph_.tocsr()
    G_prim_k30.setdiag(0.0)
    G_prim_k30.eliminate_zeros()

    # Build fuzzy graphs for primary rep using exact reducer.graph_ at k=30
    prim_pre = {ucfg["n_neighbors"]: G_prim_k30}

    sens_rows: list[dict[str, Any]] = []
    stored_cons: dict[str, tuple[np.ndarray, np.ndarray, dict[int, sp.csr_matrix], np.ndarray]] = {}

    for rname in ["A_original", "B_transformed", "C_size_spline", "C_size_linear"]:
        X_r = reps[rname][0]
        if rname == primary_rep:
            emb_r = emb_prim
            pre = prim_pre
        else:
            red_r = umap.UMAP(
                n_components=2, n_neighbors=ucfg["n_neighbors"], min_dist=ucfg["min_dist"],
                metric=ucfg["metric"], init=ucfg["init"], random_state=ucfg["random_state"], n_jobs=1,
            )
            emb_r = red_r.fit_transform(X_r)
            g30_r = red_r.graph_.tocsr()
            g30_r.setdiag(0.0)
            g30_r.eliminate_zeros()
            pre = {ucfg["n_neighbors"]: g30_r}

        C_r, Z_r, graphs_r, cell_C_r = run_consensus_clustering(
            X_r, ks=ks, resolutions=res_grid, n_seeds=n_seeds,
            base_seed=base_seed, graph_type="umap_fuzzy", algorithm="leiden",
            precomputed_graphs=pre,
        )
        stored_cons[rname] = (C_r, Z_r, graphs_r, emb_r)
        for K in K_grid:
            lbl = fcluster(Z_r, t=K, criterion="maxclust")
            ev = evaluate_partition(X_r, emb_r, graphs_r[gcfg["primary_k"]], C_r, lbl, df["clean_domain"], logN,
                                    uncertain_thresh=gcfg["uncertain_margin_threshold"])
            sens_rows.append({"representation": rname, "method": "umap_fuzzy_leiden_consensus", **ev})

        if rname == primary_rep:
            prim_cell_C = cell_C_r

    # Additional sensitivities on primary representation:
    # (1) Locally scaled Gaussian k-NN graph + Leiden consensus
    C_loc, Z_loc, graphs_loc, _ = run_consensus_clustering(
        X_prim, ks=ks, resolutions=res_grid, n_seeds=n_seeds,
        base_seed=base_seed, graph_type="locally_scaled", algorithm="leiden",
    )
    for K in K_grid:
        lbl = fcluster(Z_loc, t=K, criterion="maxclust")
        ev = evaluate_partition(X_prim, emb_prim, G_prim_k30, C_loc, lbl, df["clean_domain"], logN)
        sens_rows.append({"representation": primary_rep, "method": "locally_scaled_knn_leiden_consensus", **ev})

    # (2) UMAP fuzzy graph + Louvain consensus
    C_louv, Z_louv, _, _ = run_consensus_clustering(
        X_prim, ks=ks, resolutions=res_grid, n_seeds=n_seeds,
        base_seed=base_seed, graph_type="umap_fuzzy", algorithm="louvain",
        precomputed_graphs=stored_cons[primary_rep][2],
    )
    for K in K_grid:
        lbl = fcluster(Z_louv, t=K, criterion="maxclust")
        ev = evaluate_partition(X_prim, emb_prim, G_prim_k30, C_louv, lbl, df["clean_domain"], logN)
        sens_rows.append({"representation": primary_rep, "method": "umap_fuzzy_louvain_consensus", **ev})

    # (3) Historical Ward Euclidean baseline (for transparent historical comparison)
    Z_ward = linkage(X_prim, method="ward")
    for K in K_grid:
        lbl = fcluster(Z_ward, t=K, criterion="maxclust")
        ev = evaluate_partition(X_prim, emb_prim, G_prim_k30, None, lbl, df["clean_domain"], logN)
        sens_rows.append({"representation": primary_rep, "method": "ward_euclidean_baseline", **ev})

    # Also log legacy 5-region taxonomy from fundamental_invariant_umap_481.csv on the new & old UMAP
    leg_lbl = df["archetype"].values
    ev_leg_new = evaluate_partition(X_prim, emb_prim, G_prim_k30, None, leg_lbl, df["clean_domain"], logN)
    sens_rows.append({"representation": primary_rep, "method": "legacy_ward_k5_on_new_umap", **ev_leg_new})
    ev_leg_old = evaluate_partition(
        X_prim, df[["umap1", "umap2"]].values, G_prim_k30, None, leg_lbl, df["clean_domain"], logN
    )
    sens_rows.append({"representation": primary_rep, "method": "legacy_ward_k5_on_old_umap", **ev_leg_old})

    sens_df = pd.DataFrame(sens_rows)
    sens_df.to_csv(data_dir / "atlas_clustering_sensitivity.csv", index=False)

    # Extract primary consensus partition & assign data-driven names
    C_prim, Z_prim, graphs_prim, _ = stored_cons[primary_rep]
    raw_lbl_prim = fcluster(Z_prim, t=primary_K, criterion="maxclust")
    region_ids, id_to_name, id_to_short = assign_ordered_region_names(df, raw_lbl_prim)
    margins_prim = compute_consensus_margins(C_prim, region_ids)

    # Cross-method / cross-k / cross-representation sensitivity ARIs at primary_K
    def _cut(C_mat: np.ndarray, K: int) -> np.ndarray:
        D = np.clip(1.0 - C_mat, 0.0, 1.0)
        np.fill_diagonal(D, 0.0)
        return fcluster(linkage(squareform(D), method="average"), t=K, criterion="maxclust")

    # Single-k consensus (averaged over resolutions for each k)
    k_aris = {}
    for k in ks:
        C_k = sum(prim_cell_C[(k, r)] for r in res_grid) / len(res_grid)
        k_aris[f"k{k}_vs_consensus"] = float(adjusted_rand_score(region_ids, _cut(C_k, primary_K)))
    r_aris = {}
    for r in res_grid:
        C_res = sum(prim_cell_C[(k, r)] for k in ks) / len(ks)
        r_aris[f"res{r}_vs_consensus"] = float(adjusted_rand_score(region_ids, _cut(C_res, primary_K)))

    lbl_B_k = fcluster(stored_cons["B_transformed"][1], t=primary_K, criterion="maxclust")
    lbl_C_spl_k = fcluster(stored_cons["C_size_spline"][1], t=8, criterion="maxclust")  # peak K=8 on C_spline
    lbl_C_spl_k9 = fcluster(stored_cons["C_size_spline"][1], t=primary_K, criterion="maxclust")
    lbl_C_lin_k9 = fcluster(stored_cons["C_size_linear"][1], t=primary_K, criterion="maxclust")
    lbl_loc_k = fcluster(Z_loc, t=primary_K, criterion="maxclust")
    lbl_louv_k = fcluster(Z_louv, t=primary_K, criterion="maxclust")

    sensitivity_aris = {
        **k_aris,
        **r_aris,
        "mean_k_range_ari": float(np.mean(list(k_aris.values()))),
        "mean_resolution_ari": float(np.mean(list(r_aris.values()))),
        "locally_scaled_knn_ari": float(adjusted_rand_score(region_ids, lbl_loc_k)),
        "louvain_vs_leiden_ari": float(adjusted_rand_score(region_ids, lbl_louv_k)),
        "rep_B_transformed_ari": float(adjusted_rand_score(region_ids, lbl_B_k)),
        "rep_C_size_spline_k9_ari": float(adjusted_rand_score(region_ids, lbl_C_spl_k9)),
        "rep_C_size_spline_k8_ari": float(adjusted_rand_score(region_ids, lbl_C_spl_k)),
        "rep_C_size_linear_k9_ari": float(adjusted_rand_score(region_ids, lbl_C_lin_k9)),
        "legacy_ward_k5_ari": float(adjusted_rand_score(region_ids, leg_lbl)),
        "legacy_ward_k5_nmi": float(normalized_mutual_info_score(region_ids, leg_lbl)),
    }
    print("\nPrimary sensitivity ARIs (K=9):", json.dumps(sensitivity_aris, indent=2), flush=True)

    print("\n=== Step 6: Running UMAP embedding sensitivity sweep ===", flush=True)
    umap_sens_df = run_umap_sensitivity(X_prim, region_ids, cfg)
    umap_sens_df.to_csv(data_dir / "atlas_embedding_sensitivity.csv", index=False)

    print("\n=== Step 7 & 9: Exporting consensus coordinates, summaries, domain composition & NPZ matrices ===", flush=True)
    emb_out = pd.DataFrame({
        "independent_family": df["independent_family"].values,
        "dataset_id": df["dataset_id"].values,
        "title": df["title"].values,
        "clean_domain": df["clean_domain"].values,
        "domain": df["domain"].values,
        "subdomain": df["subdomain"].values,
        "nodes": df["nodes"].values,
        "events": df["events"].values,
        # Exact unrounded float64 UMAP coordinates
        "umap1": emb_prim[:, 0].astype(np.float64),
        "umap2": emb_prim[:, 1].astype(np.float64),
        "umap1_repB": stored_cons["B_transformed"][3][:, 0].astype(np.float64),
        "umap2_repB": stored_cons["B_transformed"][3][:, 1].astype(np.float64),
        "umap1_repC": stored_cons["C_size_spline"][3][:, 0].astype(np.float64),
        "umap2_repC": stored_cons["C_size_spline"][3][:, 1].astype(np.float64),
        "region_id": region_ids.astype(int),
        "region_name": [id_to_name[int(r)] for r in region_ids],
        "region_short_name": [id_to_short[int(r)] for r in region_ids],
        "region_id_repB": lbl_B_k.astype(int),
        "region_id_repC_k8": lbl_C_spl_k.astype(int),
        "consensus_margin": margins_prim.astype(np.float64),
        "uncertain_assignment": margins_prim < gcfg["uncertain_margin_threshold"],
        "missing_any": df["missing_any"].values,
        "missing_pattern": df["missing_pattern"].values,
        "missing_mechanism": df["missing_mechanism"].values,
        **{c: df[c].values for c in I_COLS},
        "iet_burstiness": df["iet_burstiness"].values,
        "iet_cv": df["iet_cv"].values,
        "simultaneity_fraction": df["simultaneity_fraction"].values,
        "time_resolution_ratio": df["time_resolution_ratio"].values,
        "best_iet_fit": df["best_iet_fit"].values,
        "group_S": df["group_S"].values,
        "spread_eff_10mu": df["spread_eff_10mu"].values,
        "pred_S_minus_B": df["pred_S_minus_B"].values,
        "inv_kap_sat_10mu": df["inv_kap_sat_10mu"].values,
        "is_benchmark_highlight": df["is_benchmark_highlight"].values,
        "legacy_archetype": df["archetype"].values,
        "legacy_archetype_name": df["archetype_name"].values,
    })
    emb_out.to_csv(data_dir / "atlas_embedding_consensus.csv", index=False)

    # Region summary table
    _, cond_by_r = compute_weighted_conductance(G_prim_k30, region_ids)
    reg_rows: list[dict[str, Any]] = []
    for r in range(1, primary_K + 1):
        sub = emb_out[emb_out["region_id"] == r]
        vc_dom = sub["clean_domain"].value_counts()
        p_dom = vc_dom / vc_dom.sum()
        dom_H = float(-(p_dom * np.log(p_dom)).sum())
        sp_s = sub["spread_eff_10mu"].dropna()
        gs_s = sub["group_S"].dropna()
        # Representative systems: prioritize benchmark highlights, then highest consensus margin
        rep_sub = sub.sort_values(["is_benchmark_highlight", "consensus_margin"], ascending=[False, False])
        exemplars = "; ".join(rep_sub["independent_family"].head(5).tolist())
        row: dict[str, Any] = {
            "region_id": r,
            "region_name": id_to_name[r],
            "region_short_name": id_to_short[r],
            "n_systems": int(len(sub)),
            "n_domains": int(len(vc_dom)),
            "top_domain": str(vc_dom.index[0]),
            "top_domain_share": float(vc_dom.iloc[0] / len(sub)),
            "domain_entropy": dom_H,
            "nodes_median": float(sub["nodes"].median()),
            "nodes_q25": float(sub["nodes"].quantile(0.25)),
            "nodes_q75": float(sub["nodes"].quantile(0.75)),
            "events_median": float(sub["events"].median()),
            "conductance_k30": float(cond_by_r[r]),
            "margin_median": float(sub["consensus_margin"].median()),
            "margin_q25": float(sub["consensus_margin"].quantile(0.25)),
            "margin_q75": float(sub["consensus_margin"].quantile(0.75)),
            "frac_uncertain_lt025": float(sub["uncertain_assignment"].mean()),
            "frac_missing_any": float(sub["missing_any"].mean()),
            "n_spread_10mu": int(len(sp_s)),
            "spread_10mu_median": float(sp_s.median()) if len(sp_s) else float("nan"),
            "spread_10mu_iqr": float(sp_s.quantile(0.75) - sp_s.quantile(0.25)) if len(sp_s) else float("nan"),
            "n_group_S": int(len(gs_s)),
            "group_S_median": float(gs_s.median()) if len(gs_s) else float("nan"),
            "exemplars": exemplars,
        }
        for c in I_COLS:
            cs = sub[c].dropna()
            row[f"{c}_median"] = float(cs.median()) if len(cs) else float("nan")
            row[f"{c}_iqr"] = float(cs.quantile(0.75) - cs.quantile(0.25)) if len(cs) else float("nan")
        reg_rows.append(row)
    reg_df = pd.DataFrame(reg_rows)
    reg_df.to_csv(data_dir / "atlas_region_summary.csv", index=False)

    # Domain composition across regions
    dom_comp = pd.crosstab(emb_out["clean_domain"], emb_out["region_id"])
    dom_comp.columns = [f"R{c}_{id_to_short[c]}" for c in dom_comp.columns]
    dom_comp["total"] = dom_comp.sum(axis=1)
    dom_comp.reset_index().to_csv(data_dir / "atlas_region_domain_composition.csv", index=False)

    # Export sparse neighbourhood graph and consensus co-assignment matrix as compressed NPZ
    families_arr = np.asarray(df["independent_family"].values, dtype=str)
    np.savez_compressed(
        data_dir / "atlas_neighborhood_graph.npz",
        independent_family=families_arr,
        data=G_prim_k30.data.astype(np.float64),
        indices=G_prim_k30.indices.astype(np.int32),
        indptr=G_prim_k30.indptr.astype(np.int32),
        shape=np.asarray(G_prim_k30.shape, dtype=np.int32),
        k_neighbors=np.asarray(ucfg["n_neighbors"], dtype=np.int32),
    )
    np.savez_compressed(
        data_dir / "atlas_consensus_matrix.npz",
        independent_family=families_arr,
        consensus_matrix=C_prim.astype(np.float32),
        region_id=region_ids.astype(np.int32),
        consensus_margin=margins_prim.astype(np.float64),
    )

    print("\n=== Step 11: Generating 8-panel diagnostic figure ===", flush=True)
    diag_pdf = args.figures_dir / "atlas_geometry_diagnostics.pdf"
    plot_diagnostic_figure(
        emb_out,
        stored_cons["B_transformed"][3],
        lbl_B_k,
        stored_cons["C_size_spline"][3],
        lbl_C_spl_k,
        C_prim,
        X_prim,
        id_to_short,
        diag_pdf,
    )

    # Write manifest with exact versions, config, sensitivity ARIs, and SHA-256 hashes
    out_files = [
        "atlas_structural_descriptors.csv",
        "atlas_descriptor_audit.csv",
        "atlas_embedding_consensus.csv",
        "atlas_region_summary.csv",
        "atlas_clustering_sensitivity.csv",
        "atlas_embedding_sensitivity.csv",
        "atlas_region_domain_composition.csv",
        "atlas_neighborhood_graph.npz",
        "atlas_consensus_matrix.npz",
    ]
    manifest = {
        "schema_version": "2.0.0",
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "elapsed_seconds": round(time.time() - t0, 2),
        "config": cfg,
        "environment": {
            "python": sys.version.split()[0],
            "platform": platform.platform(),
            "numpy": np.__version__,
            "scipy": scipy.__version__,
            "pandas": pd.__version__,
            "scikit_learn": sklearn.__version__,
            "umap_learn": umap.__version__,
            "igraph": ig.__version__,
            "leidenalg": leidenalg.__version__,
            "networkx": nx.__version__,
            "matplotlib": matplotlib.__version__,
        },
        "row_ordering": "Sorted lexicographically by independent_family (481 unique systems)",
        "primary_summary": {
            "representation": primary_rep,
            "k_regions": primary_K,
            "region_names": {str(k): v for k, v in id_to_name.items()},
            "primary_metrics": sens_df[
                (sens_df["representation"] == primary_rep)
                & (sens_df["method"] == "umap_fuzzy_leiden_consensus")
                & (sens_df["k_regions"] == primary_K)
            ].iloc[0].to_dict(),
            "sensitivity_aris": sensitivity_aris,
            "primary_umap_metrics": umap_sens_df[umap_sens_df["sweep_axis"] == "primary"].iloc[0].to_dict(),
            "size_adjustment_r2_spline": reps["C_size_spline"][1]["size_r2"],
            "size_adjustment_r2_linear": reps["C_size_linear"][1]["size_r2"],
        },
        "input_sha256": {
            cfg["input_table"]: sha256_file(REPO_ROOT / cfg["input_table"]),
            "configs/atlas_geometry.json": sha256_file(args.config),
        },
        "output_sha256": {
            **{f"data/{fn}": sha256_file(data_dir / fn) for fn in out_files},
            "figures/atlas_geometry_diagnostics.pdf": sha256_file(diag_pdf),
        },
    }
    (data_dir / "atlas_geometry_manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")

    print(f"\nCompleted Atlas geometry reconstruction in {time.time() - t0:.1f}s.")
    print(reg_df[["region_id", "region_name", "n_systems", "n_domains", "nodes_median", "I5_tie_recurrence_median", "spread_10mu_median", "margin_median", "frac_uncertain_lt025"]].to_string(index=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
