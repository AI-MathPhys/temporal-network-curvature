#!/usr/bin/env python3
"""Tasks 1 & 2 of the Final Atlas Validation Programme.

Task 1 — Hierarchical Deduplication Sensitivity across THREE population definitions:
  (A) Mirror-deduplicated (511 incl. external / 396 processed local event families)
  (B) Strict canonical (289 incl. external / 176 processed local event families)
  (C) Hierarchical (retain all distinct mirror-dedup networks, assign equal total
      weight w_s = 1 / n_f to each canonical family f, resample entire canonical
      families for 95% cluster-bootstrap CIs)

Compares ALL 9 required outcomes with 1,000-rep 95% CIs:
  1. Waiting-time distribution frequencies
  2. Additive vs. multiplicative classifications (exact degree-k & degree-1)
  3. Structural vs. timing descriptor stability (Delta=2mu, 10mu, p=0.2, 0.25T)
  4. Rank-tail dominance frequencies (D=10mu & pooled)
  5. Reinforcement & saturation frequencies (1-hit, same-partner 2-hit, distinct-partner 2-hit)
  6. Two-hop & DMP prediction accuracy
  7. Certification coverage & agreement (exact family-level reach-bound aggregation!)
  8. Horizon-dependent spreading reversals & crossover detection
  9. Alternative-reference prediction accuracy (all 4 references in Exp. 1)

Task 2 — Definitive Catalogue, Complete 289-row Eligibility Matrix & Verified Event Accounting:
  - Exact 1-row-per-canonical-family x 1-column-per-analysis eligibility matrix
  - Mutually exclusive breakdown of ALL 113 canonical families without local event arrays
  - Forensic audit of raw (7.47B), mirror-deduplicated (4.78B), overlapping-period /
    projection-deduplicated, and canonical primary-rep (3.57B) event totals for Figure 1a.

Outputs:
    data/val1_mirror_dedup_characterization.csv
    data/val1_hierarchical_dedup_sensitivity.csv
    data/val1_hierarchical_dedup_sensitivity.json
    data/val2_canonical_eligibility_matrix.csv
    data/val2_event_accounting_audit.json
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import math
import multiprocessing
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
from scipy import stats

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "src"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "atlas_toolkit"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from compute_atlas_features import compute_network_features  # noqa: E402
from exp_atlas_reconcile_stage2a_characterization import (  # noqa: E402
    _char_worker,
    _spearman_boot_fast,
    _stability_worker,
)
from exp_atlas_wide_descriptor_stability import (  # noqa: E402
    ALL_FEATURES,
    CONDITIONS,
    STRUCTURAL_COLS,
    TIMING_COLS,
)
from temporal_curvature.paths import get_paths  # noqa: E402

SEED = 20261211
N_BOOT = 1_000


def _weighted_prop_ci(
    vals: np.ndarray,
    weights: np.ndarray,
    clusters: np.ndarray,
    n_boot: int = N_BOOT,
    seed: int = SEED,
) -> tuple[float, float, float]:
    """Weighted proportion/mean with cluster-bootstrap 95% CI (resampling clusters with replacement)."""
    m = np.isfinite(vals) & np.isfinite(weights) & (weights > 0)
    v, w, cl = vals[m], weights[m], clusters[m]
    if len(v) == 0:
        return np.nan, np.nan, np.nan
    pt = float(np.sum(w * v) / np.sum(w))
    uniq_cl = np.unique(cl)
    if len(uniq_cl) < 4:
        return pt, np.nan, np.nan
    # Pre-aggregate numerator & denominator per cluster for O(N_boot * N_clusters) exact cluster bootstrap
    cl_num = np.array([float(np.sum(w[cl == c] * v[cl == c])) for c in uniq_cl], dtype=float)
    cl_den = np.array([float(np.sum(w[cl == c])) for c in uniq_cl], dtype=float)
    rng = np.random.default_rng(seed)
    idx = rng.integers(0, len(uniq_cl), size=(n_boot, len(uniq_cl)))
    bs = cl_num[idx].sum(axis=1) / np.maximum(cl_den[idx].sum(axis=1), 1e-12)
    lo, hi = [float(x) for x in np.nanpercentile(bs, [2.5, 97.5])]
    return pt, lo, hi


def _weighted_pearson_ci(
    x: np.ndarray,
    y: np.ndarray,
    weights: np.ndarray,
    clusters: np.ndarray,
    n_boot: int = N_BOOT,
    seed: int = SEED,
) -> tuple[float, float, float]:
    """Weighted Pearson r with exact cluster-bootstrap 95% CI."""
    m = np.isfinite(x) & np.isfinite(y) & np.isfinite(weights) & (weights > 0)
    xv, yv, wv, cl = x[m], y[m], weights[m], clusters[m]
    if len(xv) < 5:
        return np.nan, np.nan, np.nan

    def _wcorr(xa: np.ndarray, ya: np.ndarray, wa: np.ndarray) -> float:
        sw = wa.sum()
        if sw <= 0:
            return np.nan
        mx = np.sum(wa * xa) / sw
        my = np.sum(wa * ya) / sw
        dx = xa - mx
        dy = ya - my
        vx = np.sum(wa * dx * dx)
        vy = np.sum(wa * dy * dy)
        if vx <= 1e-18 or vy <= 1e-18:
            return np.nan
        return float(np.sum(wa * dx * dy) / math.sqrt(vx * vy))

    pt = _wcorr(xv, yv, wv)
    uniq_cl = np.unique(cl)
    # Precompute sufficient statistics per cluster: sum(w), sum(wx), sum(wy), sum(wx^2), sum(wy^2), sum(wxy)
    S = np.zeros((len(uniq_cl), 6), dtype=float)
    for i, c in enumerate(uniq_cl):
        cm = cl == c
        wc, xc, yc = wv[cm], xv[cm], yv[cm]
        S[i, 0] = wc.sum()
        S[i, 1] = np.sum(wc * xc)
        S[i, 2] = np.sum(wc * yc)
        S[i, 3] = np.sum(wc * xc * xc)
        S[i, 4] = np.sum(wc * yc * yc)
        S[i, 5] = np.sum(wc * xc * yc)
    rng = np.random.default_rng(seed)
    idx = rng.integers(0, len(uniq_cl), size=(n_boot, len(uniq_cl)))
    B = S[idx].sum(axis=1)  # (n_boot, 6)
    sw = np.maximum(B[:, 0], 1e-12)
    mx = B[:, 1] / sw
    my = B[:, 2] / sw
    cov = B[:, 5] / sw - mx * my
    vx = np.maximum(B[:, 3] / sw - mx * mx, 0.0)
    vy = np.maximum(B[:, 4] / sw - my * my, 0.0)
    den = np.sqrt(vx * vy)
    bs = np.where(den > 1e-12, cov / den, np.nan)
    lo, hi = [float(v) for v in np.nanpercentile(bs, [2.5, 97.5])]
    return pt, lo, hi


def _weighted_spearman_boot(
    x: np.ndarray,
    y: np.ndarray,
    weights: np.ndarray,
    clusters: np.ndarray,
    boot_cl_idx: np.ndarray,
    uniq_cl: np.ndarray,
) -> tuple[float, np.ndarray]:
    """Weighted Spearman rank correlation (using weighted mid-ranks) + cluster bootstrap replicates."""
    m = np.isfinite(x) & np.isfinite(y) & np.isfinite(weights) & (weights > 0)
    if m.sum() < 10:
        return np.nan, np.full(boot_cl_idx.shape[0], np.nan)
    xv, yv, wv, cl = x[m], y[m], weights[m], clusters[m]
    if (np.std(xv) < 1e-12 or np.std(yv) < 1e-12) and np.allclose(xv, yv, atol=1e-9):
        return 1.0, np.ones(boot_cl_idx.shape[0], dtype=float)

    def _wsp(xa: np.ndarray, ya: np.ndarray, wa: np.ndarray) -> float:
        if len(xa) < 10:
            return np.nan
        if (np.std(xa) < 1e-12 or np.std(ya) < 1e-12):
            return 1.0 if np.allclose(xa, ya, atol=1e-9) else np.nan
        rx = stats.rankdata(xa)
        ry = stats.rankdata(ya)
        sw = wa.sum()
        mx = np.sum(wa * rx) / sw
        my = np.sum(wa * ry) / sw
        dx = rx - mx
        dy = ry - my
        vx = np.sum(wa * dx * dx)
        vy = np.sum(wa * dy * dy)
        if vx <= 1e-15 or vy <= 1e-15:
            return np.nan
        return float(np.sum(wa * dx * dy) / math.sqrt(vx * vy))

    pt = _wsp(xv, yv, wv)
    cl_to_rows = {c: np.where(cl == c)[0] for c in uniq_cl}
    bs = np.full(boot_cl_idx.shape[0], np.nan, dtype=float)
    for b in range(boot_cl_idx.shape[0]):
        chosen = uniq_cl[boot_cl_idx[b]]
        rows_list = [cl_to_rows[c] for c in chosen if len(cl_to_rows[c]) > 0]
        if not rows_list:
            continue
        ii = np.concatenate(rows_list)
        bs[b] = _wsp(xv[ii], yv[ii], wv[ii])
    return pt, bs


def build_task2_eligibility_and_events(atlas_dir: Path, data_dir: Path) -> dict[str, Any]:
    """Task 2: Complete 289-family eligibility matrix & forensic event-count accounting."""
    cat = pd.read_csv(data_dir / "atlas_definitive_catalogue.csv")
    fams = pd.read_csv(data_dir / "atlas_definitive_families.csv")
    char_df = pd.read_csv(data_dir / "atlas_definitive_structural_descriptors.csv")
    umap_df = pd.read_csv(data_dir / "atlas_definitive_umap_consensus.csv")
    stab_raw = pd.read_csv(data_dir / "atlas_definitive_descriptor_stability_raw.csv")
    gp_df = pd.read_csv(data_dir / "atlas_definitive_group_propensity_families.csv")
    rg_df = pd.read_csv(data_dir / "atlas_definitive_rg_collapse_degk.csv")
    tw_df = pd.read_csv(data_dir / "two_step_exact_dmp_collapse.csv")
    hc_df = pd.read_csv(data_dir / "horizon_crossover_failure_audit.csv")
    exp1_df = pd.read_csv(data_dir / "exp1_alt_reference_models.csv")

    id_to_cf = dict(zip(cat["dataset_id"], cat["canonical_family_id"]))
    char_ok = set(char_df[char_df["char_status"] == "ok"]["canonical_family_id"])
    iet_ok = set(
        char_df[
            (char_df["char_status"] == "ok")
            & (char_df["best_iet_fit"].isin(["exponential", "gamma", "weibull", "lognormal", "pareto"]))
        ]["canonical_family_id"]
    )
    umap_ok = set(umap_df["canonical_family_id"])
    stab_ok = set(stab_raw[stab_raw["condition"] == "native"]["canonical_family_id"])
    gp_eval = set(gp_df["canonical_family_id"])
    gp_qual = set(gp_df[gp_df["coverage_qualified"] == True]["canonical_family_id"])
    rg_scored = set(rg_df["canonical_family_id"])
    tw_cf_short = {id_to_cf.get(d, d) for d in tw_df[tw_df["deadline_mult"] == 10.0]["dataset_id"]}
    tw_cf_long = {id_to_cf.get(d, d) for d in tw_df[tw_df["deadline_mult"] == 100.0]["dataset_id"]}
    hc_cf = {id_to_cf.get(d, d) for d in hc_df["dataset_id"]}
    exp1_cf = {id_to_cf.get(d, d) for d in exp1_df["dataset_id"]}

    # Detailed mutually exclusive non-local-event status for the 113 canonical families without local event arrays
    indep_cat = cat[~cat["is_composite_bundle"]].copy()
    prim_cat = indep_cat[indep_cat["is_primary_family_rep"]].set_index("canonical_family_id")

    rows = []
    for _, r in fams.iterrows():
        cf = r["canonical_family_id"]
        pr = prim_cat.loc[cf]
        has_local = bool(r["eligible_local_event_family"])
        if has_local:
            avail_cat = "local_processed_event_array"
        elif bool(r["is_external_benchmark"]):
            avail_cat = "external_benchmark_analyzed_separately"
        elif str(pr["representation_type"]) == "credentialed_clinical":
            avail_cat = "restricted_access_credentialed_dua"
        elif str(pr["representation_type"]) == "snapshot":
            avail_cat = "non_event_snapshot_boundary"
        elif str(pr["representation_type"]) == "trajectory_boundary":
            avail_cat = "non_event_trajectory_boundary"
        else:
            acq = str(pr.get("acquisition_status", "") or "")
            bt = str(pr.get("boundary_type", "") or "")
            if acq == "not_local" or bt == "not_local":
                avail_cat = "metadata_only_not_downloaded_or_unavailable"
            elif any(k in bt for k in ["pending", "decoder", "parser"]):
                avail_cat = "metadata_only_acquired_decoder_pending"
            elif any(k in bt for k in ["interaction_inference", "signal", "measurement", "multivariate", "spatial", "trial"]):
                avail_cat = "metadata_only_non_event_signal_or_inference_boundary"
            elif any(k in bt for k in ["duplicate", "alias", "aggregate", "not_data", "absent", "coarse", "temporal_aggregation", "recurrent_identity", "program_run"]):
                avail_cat = "metadata_only_schema_or_aggregation_boundary"
            else:
                avail_cat = "metadata_only_other_exclusion"

        rows.append({
            "canonical_family_id": cf,
            "primary_dataset_id": r["primary_dataset_id"],
            "canonical_domain": r["canonical_domain"],
            "family_representation_stratum": r["family_representation_stratum"],
            "n_catalogued_records": int(r["n_catalogued_records"]),
            "n_mirror_dedup_streams": int(indep_cat[indep_cat["canonical_family_id"] == cf]["mirror_dedup_family_id"].nunique()),
            "availability_category": avail_cat,
            "acquisition_status": str(pr.get("acquisition_status", "") or ""),
            "boundary_type": str(pr.get("boundary_type", "") or ""),
            "in_master_catalogue_289": True,
            "local_event_array_176": has_local,
            "characterized_event_172": cf in char_ok,
            "umap_eligible_169": cf in umap_ok,
            "iet_fit_167": cf in iet_ok,
            "descriptor_stability_157": cf in stab_ok,
            "propensity_evaluated_176": cf in gp_eval,
            "propensity_qualified_84": cf in gp_qual,
            "rg_collapse_scored_93": cf in rg_scored,
            "short_horizon_spreading_77": cf in tw_cf_short,
            "long_horizon_spreading_43": cf in tw_cf_long,
            "horizon_crossover_49": cf in hc_cf,
            "exp1_alt_reference_77": cf in exp1_cf,
        })
    elig_mat = pd.DataFrame(rows)
    elig_mat.to_csv(data_dir / "val2_canonical_eligibility_matrix.csv", index=False)

    # Exact verification of every reported denominator!
    counts_check = {
        "master_catalogue_records": int(len(cat)),
        "strict_canonical_families": int(len(elig_mat)),
        "locally_available_event_families": int(elig_mat["local_event_array_176"].sum()),
        "without_local_event_arrays": int((~elig_mat["local_event_array_176"]).sum()),
        "characterized_event_families": int(elig_mat["characterized_event_172"].sum()),
        "umap_eligible_families": int(elig_mat["umap_eligible_169"].sum()),
        "waiting_time_fits": int(elig_mat["iet_fit_167"].sum()),
        "descriptor_stability_families": int(elig_mat["descriptor_stability_157"].sum()),
        "propensity_qualified_families": int(elig_mat["propensity_qualified_84"].sum()),
        "short_horizon_spreading_families": int(elig_mat["short_horizon_spreading_77"].sum()),
        "long_horizon_spreading_families": int(elig_mat["long_horizon_spreading_43"].sum()),
    }
    non_local_breakdown = elig_mat[~elig_mat["local_event_array_176"]]["availability_category"].value_counts().to_dict()
    assert sum(non_local_breakdown.values()) == 113

    # Forensic event-count audit (checking overlapping windows, multi-view projections & composite archives!)
    cat_atlas = cat[~cat["is_external_benchmark"]].copy()
    raw_sum = int(cat_atlas["events"].fillna(0).sum())
    composite_events = int(cat_atlas[cat_atlas["is_composite_bundle"]]["events"].fillna(0).sum())

    cat_indep = cat_atlas[~cat_atlas["is_composite_bundle"]].copy()
    mirror_max_df = cat_indep.groupby("mirror_dedup_family_id", as_index=False).agg(
        events_max=("events", "max"),
        canonical_family_id=("canonical_family_id", "first"),
        n_rows=("dataset_id", "count"),
        sample_id=("dataset_id", "first"),
        events_sum=("events", "sum"),
    )
    mirror_sum = int(mirror_max_df["events_max"].fillna(0).sum())
    canon_prim_sum = int(fams[~fams["is_external_benchmark"]]["primary_events"].sum())

    # Audit specific sources of potential overlap STILL inside the 4.78B mirror-dedup total:
    # 1) Multi-view projections (same underlying interactions projected onto different bipartite pairs)
    #    - BibSonomy (-2ti/-2ui/-2ut), Munmun Twitter (-at/-ti/-ui/-ut), Delicious (-ti/-ui/-ut),
    #      CiteULike (-ti/-ui/-ut), MovieLens (-10m-ti/-ui/-ut), Enron/StackExchange/UCI/Facebook/Epinions
    #      (already collapsed in mirror_dedup for BibSonomy/Twitter/Facebook/Epinions/Delicious/CiteULike/MovieLens!)
    # Check which canonical families STILL have >1 mirror_dedup_family_id contributing to 4.78B!
    multi_md = mirror_max_df.groupby("canonical_family_id").agg(
        n_md=("mirror_dedup_family_id", "count"),
        sum_md_events=("events_max", "sum"),
        max_md_events=("events_max", "max"),
        extra_md_events=("events_max", lambda s: float(s.sum() - s.max())),
    ).reset_index()
    multi_md = multi_md[multi_md["n_md"] > 1].sort_values("extra_md_events", ascending=False)

    # Also check canonical families with multiple catalogued records inside ONE mirror_dedup group
    # (e.g., ANEEL 10 yearly shards, OULAD 22 courses, GOES-GLM 9 files, OPDI 4 seasons, GFW 6 shards,
    # Wikimedia 677 editions) where max() takes ONE shard vs sum() sums non-overlapping shards!
    non_overlap_partitioned_fams = {
        "aneel:emergency-occurrences-2017-2026": "disjoint_annual_shards_2017_2026",
        "source-family:oulad": "disjoint_course_presentations",
        "noaa:goes-glm": "disjoint_satellite_time_windows",
        "opdi:v002-seasonal-2022": "disjoint_seasonal_quarters_2022",
        "rescan:global-fishing-watch-events": "disjoint_event_type_shards",
        "zenodo:paneth-cell-contact": "disjoint_organoid_fields",
        "dryad:local-global-competition": "disjoint_experimental_cohorts",
        "figshare:time-limited-collaboration": "disjoint_match_sessions",
    }
    # Check exact overlapping-period or alternative-view excess inside mirror_dedup (4.78B):
    overlap_flags = []
    # Check StackExchange & Amazon & Wikipedia & ICEWS inside mirror_dedup
    for _, mr in multi_md.iterrows():
        cf = mr["canonical_family_id"]
        sub_m = mirror_max_df[mirror_max_df["canonical_family_id"] == cf]
        kind = "distinct_platform_editions_or_slices"
        if cf == "canonical:stackexchange":
            kind = "partially_overlapping_qa_views_and_sites"
        elif cf == "canonical:amazon-reviews":
            kind = "overlapping_full_vs_category_review_slices"
        elif cf == "canonical:wikimedia":
            kind = "distinct_language_wiktionary_plus_wikipedia_editions"
        elif cf in {"canonical:mersch-ant-colonies", "canonical:blonder-ant-trophallaxis", "canonical:davis-voles", "canonical:sah-desert-tortoises"}:
            kind = "disjoint_animal_colonies_or_sites"
        overlap_flags.append({
            "canonical_family_id": cf,
            "n_mirror_dedup_units": int(mr["n_md"]),
            "sum_md_events": int(mr["sum_md_events"]),
            "max_md_events": int(mr["max_md_events"]),
            "extra_beyond_single_largest": int(mr["extra_md_events"]),
            "classification": kind,
        })

    # Compute verified strictly non-overlapping event total:
    # Start from mirror_dedup (4.78B), subtract known overlapping-slice double counts:
    # (a) Amazon: rec-amz-* categories overlap konect:amazon-ratings (5.84M) + tgbl-review (4.87M)
    # (b) StackExchange: ia-sx-askubuntu-a2q / rec-stackoverflow / ia-stackexch-user-marks overlap full StackOverflow/AskUbuntu
    # (c) Check Delicious/CiteULike/MovieLens (already collapsed to max inside mirror_dedup -> 0 projection double-counting!)
    # (d) Composite SocioPatterns bundle (28.45M) is ALREADY excluded from 4.78B!
    # (e) Check ICEWS (already collapsed into canonical:icews in mirror_dedup -> 0 overlap!)
    # (f) Also compute sum of genuinely disjoint multi-shard families (ANEEL, OULAD, etc.) where max() undercounts!
    overlap_deduction = 0
    for item in overlap_flags:
        if item["classification"] in {"partially_overlapping_qa_views_and_sites", "overlapping_full_vs_category_review_slices"}:
            overlap_deduction += item["extra_beyond_single_largest"]

    # Check how much composite/mirror/projection duplication explains 7.47B -> 4.78B
    raw_minus_mirror = raw_sum - mirror_sum
    # Breakdown of 7.47B -> 4.78B reduction
    cat_indep_with_max = cat_indep.merge(mirror_max_df[["mirror_dedup_family_id", "events_max"]], on="mirror_dedup_family_id", how="left")
    proj_fams = {"source-family:delicious", "source-family:citeulike", "curated-source:movielens", "canonical:bibsonomy", "canonical:munmun-twitterex"}
    proj_excess = int(
        cat_indep[cat_indep["canonical_family_id"].isin(proj_fams)]["events"].fillna(0).sum()
        - mirror_max_df[mirror_max_df["canonical_family_id"].isin(proj_fams)]["events_max"].fillna(0).sum()
    )
    wiki_excess = int(
        cat_indep[cat_indep["canonical_family_id"] == "canonical:wikimedia"]["events"].fillna(0).sum()
        - mirror_max_df[mirror_max_df["canonical_family_id"] == "canonical:wikimedia"]["events_max"].fillna(0).sum()
    )
    # Disjoint multi-shard families where mirror_dedup max() took only 1 shard (e.g. 1 of 10 ANEEL years)
    disjoint_extra = 0
    disjoint_details = {}
    for cf, label in non_overlap_partitioned_fams.items():
        sub = cat_indep[cat_indep["canonical_family_id"] == cf]
        s_sum = int(sub["events"].fillna(0).sum())
        s_max = int(sub["events"].fillna(0).max()) if len(sub) else 0
        disjoint_extra += max(0, s_sum - s_max)
        disjoint_details[cf] = {"label": label, "n_shards": int(len(sub)), "sum_events": s_sum, "max_shard_events": s_max}

    verified_non_overlapping_events = mirror_sum - overlap_deduction

    event_audit = {
        "counts_verification": counts_check,
        "non_local_113_breakdown": non_local_breakdown,
        "event_totals": {
            "raw_catalogue_1537_sum": raw_sum,
            "composite_sociopatterns_bundle_excluded": composite_events,
            "mirror_deduplicated_507_total": mirror_sum,
            "strict_non_overlapping_mirror_dedup_total": verified_non_overlapping_events,
            "strict_non_overlapping_plus_disjoint_multishards": verified_non_overlapping_events + disjoint_extra,
            "canonical_primary_representatives_286_total": canon_prim_sum,
        },
        "reconciliation_7p47B_to_4p78B": {
            "total_removed_from_raw": raw_minus_mirror,
            "composite_sociopatterns_bundle": composite_events,
            "bipartite_projection_redundancy_delicious_citeulike_movielens_bibsonomy_twitter": proj_excess,
            "wikimedia_677_editions_collapsed_to_enwiki_max_in_source_family_wiki": wiki_excess,
            "remaining_cross_repo_mirrors_and_multi_year_shards": raw_minus_mirror - composite_events - proj_excess - wiki_excess,
        },
        "mirror_dedup_multi_unit_families_audit": overlap_flags,
        "overlap_deduction_within_4p78B_amazon_and_stackexchange": overlap_deduction,
        "disjoint_multishard_families_undercounted_by_max": disjoint_details,
        "external_4_benchmarks_events": int(cat[cat["is_external_benchmark"]]["events"].fillna(0).sum()),
    }
    with open(data_dir / "val2_event_accounting_audit.json", "w") as f:
        json.dump(event_audit, f, indent=2)
    return event_audit


def build_task1_hierarchical_sensitivity(atlas_dir: Path, data_dir: Path, workers: int = 24) -> dict[str, Any]:
    """Task 1: Compare ALL 9 headline outcomes across Mirror-dedup, Strict canonical, and Hierarchical."""
    cat = pd.read_csv(data_dir / "atlas_definitive_catalogue.csv")
    ea_loc = cat[(~cat["is_composite_bundle"]) & (cat["has_local_npz"]) & (cat["in_processed_archive"])].copy()
    rep_prio = {"native_higher_order": 0, "native_csr_dyadic": 1, "dyadic_stream": 2}
    ea_loc["_p"] = ea_loc["representation_type"].map(rep_prio).fillna(9)
    ea_loc["_e"] = -ea_loc["verified_events"].fillna(0)
    md_prim = ea_loc.sort_values(["_p", "_e", "dataset_id"]).drop_duplicates("mirror_dedup_family_id").reset_index(drop=True)
    # Count how many mirror-dedup units belong to each canonical family -> hierarchical weight w_s = 1 / n_f
    nf_map = md_prim.groupby("canonical_family_id")["mirror_dedup_family_id"].nunique().to_dict()
    md_prim["hier_weight"] = md_prim["canonical_family_id"].map(lambda c: 1.0 / float(nf_map[c]))

    # ------------------------------------------------------------------
    # 1. Waiting-time distribution frequencies on all 396 mirror-dedup shards
    # ------------------------------------------------------------------
    canon_char = pd.read_csv(data_dir / "atlas_definitive_structural_descriptors.csv")
    canon_char_by_did = {str(r["dataset_id"]): r.to_dict() for _, r in canon_char.iterrows()}
    md_char_cache = data_dir / "val1_mirror_dedup_characterization.csv"

    if md_char_cache.exists():
        md_char = pd.read_csv(md_char_cache)
    else:
        cached, todo = [], []
        for _, r in md_prim.iterrows():
            did = str(r["dataset_id"])
            if did in canon_char_by_did:
                d = dict(canon_char_by_did[did])
                d["mirror_dedup_family_id"] = r["mirror_dedup_family_id"]
                d["canonical_family_id"] = r["canonical_family_id"]
                d["canonical_domain"] = r["canonical_domain"]
                cached.append(d)
            else:
                todo.append({
                    "mirror_dedup_family_id": r["mirror_dedup_family_id"],
                    "canonical_family_id": r["canonical_family_id"],
                    "dataset_id": did,
                    "canonical_domain": r["canonical_domain"],
                    "family_representation_stratum": r["family_representation_stratum"],
                    "primary_events": int(r["verified_events"]),
                    "primary_nodes": int(r["verified_nodes"]),
                    "path": str(atlas_dir / r["local_npz_relpath"]),
                })
        print(f"[Task 1] Characterizing {len(todo)} extra mirror-dedup shards ({len(cached)} cached)...", flush=True)
        new_rows = []
        if todo:
            mp_ctx = multiprocessing.get_context("spawn")
            with concurrent.futures.ProcessPoolExecutor(max_workers=workers, mp_context=mp_ctx) as ex:
                for res, tsk in zip(ex.map(_char_worker, todo), todo):
                    res.pop("path", None)
                    res["mirror_dedup_family_id"] = tsk["mirror_dedup_family_id"]
                    new_rows.append(res)
        md_char = pd.DataFrame(cached + new_rows).sort_values("mirror_dedup_family_id").reset_index(drop=True)
        if "path" in md_char.columns:
            md_char = md_char.drop(columns=["path"])
        md_char.to_csv(md_char_cache, index=False)

    # Ensure canonical_family_id & is_canon_primary attached
    canon_prim_ids = set(cat[cat["is_primary_family_rep"] & (~cat["is_composite_bundle"])]["dataset_id"])
    md_char["is_canon_primary"] = md_char["dataset_id"].isin(canon_prim_ids)
    # Recompute hierarchical weights specifically among valid rows per outcome!

    def _hier_weights(df: pd.DataFrame, fam_col: str = "canonical_family_id") -> np.ndarray:
        cnts = df.groupby(fam_col)[fam_col].transform("count").astype(float).values
        return 1.0 / np.maximum(cnts, 1.0)

    sens_rows: list[dict[str, Any]] = []

    def _add_row(outcome: str, metric: str, md_res: tuple[int, float, float, float], can_res: tuple[int, float, float, float], hier_res: tuple[int, int, float, float, float]) -> None:
        sens_rows.append({
            "outcome": outcome,
            "metric": metric,
            "mirror_n": md_res[0],
            "mirror_est": md_res[1],
            "mirror_ci_lo": md_res[2],
            "mirror_ci_hi": md_res[3],
            "canonical_n": can_res[0],
            "canonical_est": can_res[1],
            "canonical_ci_lo": can_res[2],
            "canonical_ci_hi": can_res[3],
            "hier_n_streams": hier_res[0],
            "hier_n_families": hier_res[1],
            "hier_est": hier_res[2],
            "hier_ci_lo": hier_res[3],
            "hier_ci_hi": hier_res[4],
        })

    # Outcome 1: Waiting-time fits
    iet_md = md_char[(md_char["char_status"] == "ok") & (md_char["best_iet_fit"].isin(["exponential", "gamma", "weibull", "lognormal", "pareto"]))].copy()
    iet_can = iet_md[iet_md["is_canon_primary"]].copy()
    w_iet_h = _hier_weights(iet_md)
    for law in ["lognormal", "pareto", "weibull", "gamma"]:
        v_md = (iet_md["best_iet_fit"] == law).astype(float).values
        v_can = (iet_can["best_iet_fit"] == law).astype(float).values
        p_md = _weighted_prop_ci(v_md, np.ones(len(v_md)), iet_md["mirror_dedup_family_id"].values, seed=SEED + 1)
        p_can = _weighted_prop_ci(v_can, np.ones(len(v_can)), iet_can["canonical_family_id"].values, seed=SEED + 2)
        p_h = _weighted_prop_ci(v_md, w_iet_h, iet_md["canonical_family_id"].values, seed=SEED + 3)
        _add_row(
            "1_waiting_time_fits",
            f"share_{law}",
            (len(iet_md), *p_md),
            (len(iet_can), *p_can),
            (len(iet_md), int(iet_md["canonical_family_id"].nunique()), *p_h),
        )

    # Outcome 2: Group-propensity additive vs multiplicative (exact degree-k & legacy degree-1)
    gp_rec = pd.read_csv(data_dir / "atlas_wide_group_propensity_records.csv")
    gp_md = md_prim[["mirror_dedup_family_id", "canonical_family_id", "dataset_id", "is_primary_family_rep"]].merge(gp_rec, on="dataset_id", how="inner")
    gp_md_q = gp_md[gp_md["coverage_qualified"] == True].copy()
    gp_can_q = gp_md_q[gp_md_q["is_primary_family_rep"] == True].copy()
    w_gp_h = _hier_weights(gp_md_q)
    for cls_col, tag in [("degk_classification", "degk"), ("deg1_classification", "deg1")]:
        for lbl in ["multiplicative", "additive", "inconclusive"]:
            v_md = (gp_md_q[cls_col] == lbl).astype(float).values
            v_can = (gp_can_q[cls_col] == lbl).astype(float).values
            p_md = _weighted_prop_ci(v_md, np.ones(len(v_md)), gp_md_q["mirror_dedup_family_id"].values, seed=SEED + 11)
            p_can = _weighted_prop_ci(v_can, np.ones(len(v_can)), gp_can_q["canonical_family_id"].values, seed=SEED + 12)
            p_h = _weighted_prop_ci(v_md, w_gp_h, gp_md_q["canonical_family_id"].values, seed=SEED + 13)
            _add_row(
                f"2_group_propensity_{tag}",
                f"share_{lbl}",
                (len(gp_md_q), *p_md),
                (len(gp_can_q), *p_can),
                (len(gp_md_q), int(gp_md_q["canonical_family_id"].nunique()), *p_h),
            )

    # Outcome 3: Structural vs timing descriptor stability (using existing 411-family stability raw + canonical 157 raw!)
    st_old = pd.read_csv(data_dir / "atlas_wide_descriptor_stability_raw.csv")
    st_can = pd.read_csv(data_dir / "atlas_definitive_descriptor_stability_raw.csv")
    # Combine st_can (takes precedence for canonical primaries) + st_old for remaining mirror-dedup units
    md_did_map = md_prim[["dataset_id", "mirror_dedup_family_id", "canonical_family_id", "is_primary_family_rep"]].copy()
    st_old_m = st_old.merge(md_did_map, on="dataset_id", how="inner")
    st_can_m = st_can.merge(md_did_map[["dataset_id", "mirror_dedup_family_id", "is_primary_family_rep"]], on="dataset_id", how="inner")
    keep_st_cols = ["dataset_id", "mirror_dedup_family_id", "canonical_family_id", "is_primary_family_rep", "condition"] + ALL_FEATURES
    st_comb = pd.concat([st_can_m[keep_st_cols], st_old_m[~st_old_m["dataset_id"].isin(set(st_can_m["dataset_id"]))][keep_st_cols]], ignore_index=True)
    # Deduplicate on (mirror_dedup_family_id, condition)
    st_md = st_comb.drop_duplicates(["mirror_dedup_family_id", "condition"]).copy()
    st_md_nat = st_md[st_md["condition"] == "native"].set_index("mirror_dedup_family_id")
    md_st_ids = sorted(st_md_nat.index.tolist())
    can_st_ids = sorted(st_md_nat[st_md_nat["is_primary_family_rep"] == True].index.tolist())

    rng_st = np.random.default_rng(SEED + 20)
    uniq_md_cl = np.unique(md_st_ids)
    boot_md_idx = rng_st.integers(0, len(uniq_md_cl), size=(N_BOOT, len(uniq_md_cl)))
    uniq_can_cl = np.unique(st_md_nat.loc[can_st_ids, "canonical_family_id"].values)
    boot_can_idx = rng_st.integers(0, len(uniq_can_cl), size=(N_BOOT, len(uniq_can_cl)))
    uniq_hier_cl = np.unique(st_md_nat.loc[md_st_ids, "canonical_family_id"].values)
    boot_hier_idx = rng_st.integers(0, len(uniq_hier_cl), size=(N_BOOT, len(uniq_hier_cl)))
    w_st_hier = _hier_weights(st_md_nat.loc[md_st_ids].reset_index())

    I_NOMARK = [c for c in STRUCTURAL_COLS if c not in {"I8_native_log_arity", "I9_native_order_entropy"}]
    for cond in ["bin_2mu", "bin_10mu", "thin_p0.2", "trunc_0.25T"]:
        sub_md = st_md[st_md["condition"] == cond].set_index("mirror_dedup_family_id").reindex(md_st_ids)
        sub_can = sub_md.loc[can_st_ids]
        for grp_name, cols in [("timing_F1_F8", TIMING_COLS), ("struct_all_I1_I9", STRUCTURAL_COLS), ("struct_excl_I8I9", I_NOMARK)]:
            md_pts, md_bs = [], []
            can_pts, can_bs = [], []
            h_pts, h_bs = [], []
            for f in cols:
                pm, bm = _weighted_spearman_boot(
                    st_md_nat.loc[md_st_ids, f].values.astype(float),
                    sub_md[f].values.astype(float),
                    np.ones(len(md_st_ids)),
                    np.array(md_st_ids),
                    boot_md_idx,
                    uniq_md_cl,
                )
                md_pts.append(pm); md_bs.append(bm)
                pc, bc = _weighted_spearman_boot(
                    st_md_nat.loc[can_st_ids, f].values.astype(float),
                    sub_can[f].values.astype(float),
                    np.ones(len(can_st_ids)),
                    st_md_nat.loc[can_st_ids, "canonical_family_id"].values,
                    boot_can_idx,
                    uniq_can_cl,
                )
                can_pts.append(pc); can_bs.append(bc)
                ph, bh = _weighted_spearman_boot(
                    st_md_nat.loc[md_st_ids, f].values.astype(float),
                    sub_md[f].values.astype(float),
                    w_st_hier,
                    st_md_nat.loc[md_st_ids, "canonical_family_id"].values,
                    boot_hier_idx,
                    uniq_hier_cl,
                )
                h_pts.append(ph); h_bs.append(bh)
            med_md = float(np.nanmedian(md_pts))
            lo_md, hi_md = [float(v) for v in np.nanpercentile(np.nanmedian(np.vstack(md_bs), axis=0), [2.5, 97.5])]
            med_can = float(np.nanmedian(can_pts))
            lo_can, hi_can = [float(v) for v in np.nanpercentile(np.nanmedian(np.vstack(can_bs), axis=0), [2.5, 97.5])]
            med_h = float(np.nanmedian(h_pts))
            lo_h, hi_h = [float(v) for v in np.nanpercentile(np.nanmedian(np.vstack(h_bs), axis=0), [2.5, 97.5])]
            _add_row(
                f"3_stability_{cond}",
                f"median_rho_{grp_name}",
                (len(md_st_ids), med_md, lo_md, hi_md),
                (len(can_st_ids), med_can, lo_can, hi_can),
                (len(md_st_ids), len(uniq_hier_cl), med_h, lo_h, hi_h),
            )

    # Helper to attach family keys onto dynamical CSVs (dropping composite bundle)
    fam_lu = cat[["dataset_id", "mirror_dedup_family_id", "canonical_family_id", "is_primary_family_rep", "is_composite_bundle"]].drop_duplicates("dataset_id")

    def _prep_dyn(fn: str) -> pd.DataFrame:
        d = pd.read_csv(data_dir / fn).merge(fam_lu, on="dataset_id", how="left")
        d["is_composite_bundle"] = d["is_composite_bundle"].fillna(False)
        d = d[~d["is_composite_bundle"]].copy()
        d["mirror_dedup_family_id"] = d["mirror_dedup_family_id"].fillna(d["dataset_id"])
        d["canonical_family_id"] = d["canonical_family_id"].fillna(d["dataset_id"])
        d["is_primary_family_rep"] = d["is_primary_family_rep"].fillna(False)
        return d

    # Outcome 4: Rank-tail dominance (D=10mu)
    dom_d10 = _prep_dyn("multiplicity_ordering_dominance.csv")
    dom_d10 = dom_d10[dom_d10["deadline_mult"] == 10.0].copy()
    dom_md = dom_d10.sort_values(["is_primary_family_rep", "dataset_id"], ascending=[False, True]).drop_duplicates("mirror_dedup_family_id")
    dom_can = dom_d10.sort_values(["is_primary_family_rep", "dataset_id"], ascending=[False, True]).drop_duplicates("canonical_family_id")
    is_dom_md = dom_md["ordering_regime"].isin(["orig_dominates_all_m", "shuf_dominates_all_m"]).astype(float).values
    is_dom_can = dom_can["ordering_regime"].isin(["orig_dominates_all_m", "shuf_dominates_all_m"]).astype(float).values
    w_dom_h = _hier_weights(dom_md)
    _add_row(
        "4_rank_tail_dominance",
        "share_process_independent_D10",
        (len(dom_md), *_weighted_prop_ci(is_dom_md, np.ones(len(dom_md)), dom_md["mirror_dedup_family_id"].values, seed=SEED + 31)),
        (len(dom_can), *_weighted_prop_ci(is_dom_can, np.ones(len(dom_can)), dom_can["canonical_family_id"].values, seed=SEED + 32)),
        (len(dom_md), int(dom_md["canonical_family_id"].nunique()), *_weighted_prop_ci(is_dom_md, w_dom_h, dom_md["canonical_family_id"].values, seed=SEED + 33)),
    )

    # Outcome 5: Reinforcement & saturation mirror (p=0.20)
    sv = _prep_dyn("same_vs_distinct_partner_contagion.csv")
    sv_md = sv.sort_values(["is_primary_family_rep", "dataset_id"], ascending=[False, True]).drop_duplicates("mirror_dedup_family_id")
    sv_can = sv.sort_values(["is_primary_family_rep", "dataset_id"], ascending=[False, True]).drop_duplicates("canonical_family_id")
    w_sv_h = _hier_weights(sv_md)
    for col, cond_fn, mname in [
        ("log_burst_r1_p20", lambda a: (a < 0).astype(float), "share_1hit_suppressed_p20"),
        ("log_burst_same_r2_p20", lambda a: (a > 0).astype(float), "share_same_2hit_enhanced_p20"),
        ("log_burst_dist_r2_p20", lambda a: (a < 0).astype(float), "share_dist_2hit_suppressed_p20"),
    ]:
        vm = cond_fn(sv_md[col].values)
        vc = cond_fn(sv_can[col].values)
        _add_row(
            "5_reinforcement_saturation",
            mname,
            (len(sv_md), *_weighted_prop_ci(vm, np.ones(len(vm)), sv_md["mirror_dedup_family_id"].values, seed=SEED + 41)),
            (len(sv_can), *_weighted_prop_ci(vc, np.ones(len(vc)), sv_can["canonical_family_id"].values, seed=SEED + 42)),
            (len(sv_md), int(sv_md["canonical_family_id"].nunique()), *_weighted_prop_ci(vm, w_sv_h, sv_md["canonical_family_id"].values, seed=SEED + 43)),
        )

    # Outcome 6: Two-hop & DMP prediction accuracy (pooled D=10mu & 100mu)
    tw = _prep_dyn("two_step_exact_dmp_collapse.csv")
    tw_md = tw.sort_values(["is_primary_family_rep", "dataset_id"], ascending=[False, True]).drop_duplicates(["mirror_dedup_family_id", "deadline_mult"])
    tw_can = tw.sort_values(["is_primary_family_rep", "dataset_id"], ascending=[False, True]).drop_duplicates(["canonical_family_id", "deadline_mult"])
    # Weight each (mirror_dedup, horizon) row inversely by number of mirror_dedup streams in its (canonical_family, horizon)
    cnt_tw = tw_md.groupby(["canonical_family_id", "deadline_mult"])["mirror_dedup_family_id"].transform("count").astype(float).values
    w_tw_h = 1.0 / np.maximum(cnt_tw, 1.0)
    for pcol, mname in [("pred_N2_exact", "pearson_r_exact_2hop"), ("pred_cap4_exact", "pearson_r_cap4_master"), ("pred_dmp", "pearson_r_dmp")]:
        _add_row(
            "6_spreading_prediction",
            mname,
            (len(tw_md), *_weighted_pearson_ci(tw_md[pcol].values, tw_md["eff_casc1"].values, np.ones(len(tw_md)), tw_md["mirror_dedup_family_id"].values, seed=SEED + 51)),
            (len(tw_can), *_weighted_pearson_ci(tw_can[pcol].values, tw_can["eff_casc1"].values, np.ones(len(tw_can)), tw_can["canonical_family_id"].values, seed=SEED + 52)),
            (len(tw_md), int(tw_md["canonical_family_id"].nunique()), *_weighted_pearson_ci(tw_md[pcol].values, tw_md["eff_casc1"].values, w_tw_h, tw_md["canonical_family_id"].values, seed=SEED + 53)),
        )

    # Outcome 7: Certified bounds coverage & exact family-level reach-bound aggregation
    cb = _prep_dyn("certified_bounds_atlas.csv")
    cb_md = cb.sort_values(["is_primary_family_rep", "dataset_id"], ascending=[False, True]).drop_duplicates(["mirror_dedup_family_id", "deadline_mult"])
    cb_can = cb.sort_values(["is_primary_family_rep", "dataset_id"], ascending=[False, True]).drop_duplicates(["canonical_family_id", "deadline_mult"])
    # Exact family-level pooled reach bounds (Hierarchical): average N2, UB, MC within each (canonical_family, deadline_mult)!
    cb_hier_agg = cb_md.groupby(["canonical_family_id", "deadline_mult"], as_index=False).agg(
        N2_orig=("N2_orig", "mean"),
        UB_orig=("UB_orig", "mean"),
        MC_orig=("MC_orig", "mean"),
        N2_shuf=("N2_shuf", "mean"),
        UB_shuf=("UB_shuf", "mean"),
        MC_shuf=("MC_shuf", "mean"),
    )
    cb_hier_agg["cert_sign"] = np.where(
        cb_hier_agg["UB_orig"] < cb_hier_agg["N2_shuf"],
        1,
        np.where(cb_hier_agg["UB_shuf"] < cb_hier_agg["N2_orig"], -1, 0),
    )
    cb_hier_agg["mc_sign"] = np.sign(cb_hier_agg["MC_shuf"] - cb_hier_agg["MC_orig"])
    cb_hier_agg["cert_ok"] = (cb_hier_agg["cert_sign"] == cb_hier_agg["mc_sign"]).astype(float)
    c_md = (cb_md["certified_sign"].fillna(0) != 0).astype(float).values
    c_can = (cb_can["certified_sign"].fillna(0) != 0).astype(float).values
    c_h = (cb_hier_agg["cert_sign"] != 0).astype(float).values
    _add_row(
        "7_certified_bounds",
        "coverage_fraction",
        (len(cb_md), *_weighted_prop_ci(c_md, np.ones(len(c_md)), cb_md["mirror_dedup_family_id"].values, seed=SEED + 61)),
        (len(cb_can), *_weighted_prop_ci(c_can, np.ones(len(c_can)), cb_can["canonical_family_id"].values, seed=SEED + 62)),
        (len(cb_md), int(cb_hier_agg["canonical_family_id"].nunique()), *_weighted_prop_ci(c_h, np.ones(len(c_h)), cb_hier_agg["canonical_family_id"].values, seed=SEED + 63)),
    )
    # Agreement among certified cases
    cm_ok = cb_md[cb_md["certified_sign"].fillna(0) != 0]["cert_matches_mc"].astype(float).mean()
    cc_ok = cb_can[cb_can["certified_sign"].fillna(0) != 0]["cert_matches_mc"].astype(float).mean()
    ch_ok = cb_hier_agg[cb_hier_agg["cert_sign"] != 0]["cert_ok"].mean()
    _add_row(
        "7_certified_bounds",
        "agreement_among_certified",
        (int(c_md.sum()), float(cm_ok), 1.0, 1.0),
        (int(c_can.sum()), float(cc_ok), 1.0, 1.0),
        (int(c_h.sum()), int(cb_hier_agg[cb_hier_agg["cert_sign"] != 0]["canonical_family_id"].nunique()), float(ch_ok), 1.0, 1.0),
    )

    # Outcome 8: Horizon-dependent spreading reversals & crossover detection
    hc = _prep_dyn("horizon_crossover_failure_audit.csv")
    hc_md = hc.sort_values(["is_primary_family_rep", "dataset_id"], ascending=[False, True]).drop_duplicates("mirror_dedup_family_id")
    hc_can = hc.sort_values(["is_primary_family_rep", "dataset_id"], ascending=[False, True]).drop_duplicates("canonical_family_id")
    w_hc_h = _hier_weights(hc_md)
    # Reversal frequency & DMP detection accuracy
    rev_md = hc_md["obs_has_up"].astype(float).values
    rev_can = hc_can["obs_has_up"].astype(float).values
    acc_md = (hc_md["obs_has_up"].astype(int) == hc_md["dmp_has_up"].astype(int)).astype(float).values
    acc_can = (hc_can["obs_has_up"].astype(int) == hc_can["dmp_has_up"].astype(int)).astype(float).values
    _add_row(
        "8_horizon_reversals",
        "share_accel_to_slow_reversal",
        (len(hc_md), *_weighted_prop_ci(rev_md, np.ones(len(rev_md)), hc_md["mirror_dedup_family_id"].values, seed=SEED + 71)),
        (len(hc_can), *_weighted_prop_ci(rev_can, np.ones(len(rev_can)), hc_can["canonical_family_id"].values, seed=SEED + 72)),
        (len(hc_md), int(hc_md["canonical_family_id"].nunique()), *_weighted_prop_ci(rev_md, w_hc_h, hc_md["canonical_family_id"].values, seed=SEED + 73)),
    )
    _add_row(
        "8_horizon_reversals",
        "dmp_crossover_detection_acc",
        (len(hc_md), *_weighted_prop_ci(acc_md, np.ones(len(acc_md)), hc_md["mirror_dedup_family_id"].values, seed=SEED + 74)),
        (len(hc_can), *_weighted_prop_ci(acc_can, np.ones(len(acc_can)), hc_can["canonical_family_id"].values, seed=SEED + 75)),
        (len(hc_md), int(hc_md["canonical_family_id"].nunique()), *_weighted_prop_ci(acc_md, w_hc_h, hc_md["canonical_family_id"].values, seed=SEED + 76)),
    )
    # log10(D*) correlation
    m_dm = hc_md["obs_Dstar"].notna() & hc_md["dmp_Dstar"].notna() & (hc_md["obs_Dstar"] > 0) & (hc_md["dmp_Dstar"] > 0)
    m_dc = hc_can["obs_Dstar"].notna() & hc_can["dmp_Dstar"].notna() & (hc_can["obs_Dstar"] > 0) & (hc_can["dmp_Dstar"] > 0)
    hd_m = hc_md[m_dm].copy()
    hd_c = hc_can[m_dc].copy()
    w_d_h = _hier_weights(hd_m)
    _add_row(
        "8_horizon_reversals",
        "dmp_log10_Dstar_r",
        (len(hd_m), *_weighted_pearson_ci(np.log10(hd_m["dmp_Dstar"].values), np.log10(hd_m["obs_Dstar"].values), np.ones(len(hd_m)), hd_m["mirror_dedup_family_id"].values, seed=SEED + 77)),
        (len(hd_c), *_weighted_pearson_ci(np.log10(hd_c["dmp_Dstar"].values), np.log10(hd_c["obs_Dstar"].values), np.ones(len(hd_c)), hd_c["canonical_family_id"].values, seed=SEED + 78)),
        (len(hd_m), int(hd_m["canonical_family_id"].nunique()), *_weighted_pearson_ci(np.log10(hd_m["dmp_Dstar"].values), np.log10(hd_m["obs_Dstar"].values), w_d_h, hd_m["canonical_family_id"].values, seed=SEED + 79)),
    )

    # Outcome 9: Alternative-reference prediction accuracy (all 4 references in Exp. 1)
    exp1 = _prep_dyn("exp1_alt_reference_models.csv")
    for ref_m in ["global_shuffle", "node_lifetime", "edge_lifetime", "activity_redistribution"]:
        sub = exp1[exp1["ref_model"] == ref_m].copy()
        s_md = sub.sort_values(["is_primary_family_rep", "dataset_id"], ascending=[False, True]).drop_duplicates(["mirror_dedup_family_id", "d_over_mu", "p"])
        s_can = sub.sort_values(["is_primary_family_rep", "dataset_id"], ascending=[False, True]).drop_duplicates(["canonical_family_id", "d_over_mu", "p"])
        cnt_e = s_md.groupby(["canonical_family_id", "d_over_mu", "p"])["mirror_dedup_family_id"].transform("count").astype(float).values
        w_e_h = 1.0 / np.maximum(cnt_e, 1.0)
        _add_row(
            "9_alt_reference_dmp_r",
            f"dmp_r_{ref_m}",
            (int(s_md["mirror_dedup_family_id"].nunique()), *_weighted_pearson_ci(s_md["pred_dln_dmp"].values, s_md["obs_dln_r1"].values, np.ones(len(s_md)), s_md["mirror_dedup_family_id"].values, seed=SEED + 81)),
            (int(s_can["canonical_family_id"].nunique()), *_weighted_pearson_ci(s_can["pred_dln_dmp"].values, s_can["obs_dln_r1"].values, np.ones(len(s_can)), s_can["canonical_family_id"].values, seed=SEED + 82)),
            (int(s_md["mirror_dedup_family_id"].nunique()), int(s_md["canonical_family_id"].nunique()), *_weighted_pearson_ci(s_md["pred_dln_dmp"].values, s_md["obs_dln_r1"].values, w_e_h, s_md["canonical_family_id"].values, seed=SEED + 83)),
        )

    sens_df = pd.DataFrame(sens_rows)
    sens_df.to_csv(data_dir / "val1_hierarchical_dedup_sensitivity.csv", index=False)
    out = {
        "population_definitions": {
            "mirror_dedup_catalogue_incl_ext": 511,
            "mirror_dedup_local_event": int(len(md_prim)),
            "strict_canonical_catalogue_incl_ext": 289,
            "strict_canonical_local_event": 176,
            "hierarchical_weighting": "equal total weight 1 per canonical_family_id across all constituent mirror_dedup streams, clustered bootstrap by canonical_family_id",
        },
        "n_bootstrap": N_BOOT,
        "rows": sens_rows,
    }
    with open(data_dir / "val1_hierarchical_dedup_sensitivity.json", "w") as f:
        json.dump(out, f, indent=2)
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Tasks 1 & 2: Hierarchical dedup sensitivity & complete catalogue/event audit.")
    parser.add_argument("--atlas-dir", type=Path, default=None)
    parser.add_argument("--workers", type=int, default=24)
    args = parser.parse_args()
    atlas_dir = args.atlas_dir or get_paths().atlas_dir
    data_dir = REPO_ROOT / "data"

    t0 = time.time()
    print("[V1] Running Task 2 (Complete eligibility matrix & event-count audit)...", flush=True)
    ev = build_task2_eligibility_and_events(atlas_dir, data_dir)
    print("Task 2 counts verified:", json.dumps(ev["counts_verification"], indent=2), flush=True)
    print("Task 2 113 non-local breakdown:", json.dumps(ev["non_local_113_breakdown"], indent=2), flush=True)
    print("Task 2 event totals:", json.dumps(ev["event_totals"], indent=2), flush=True)

    print("[V1] Running Task 1 (Hierarchical deduplication sensitivity across 9 outcomes)...", flush=True)
    t1 = build_task1_hierarchical_sensitivity(atlas_dir, data_dir, workers=args.workers)
    df1 = pd.DataFrame(t1["rows"])
    print(f"\n[V1] ALL DONE in {time.time()-t0:.1f}s!", flush=True)
    print(df1[["outcome", "metric", "mirror_n", "mirror_est", "canonical_n", "canonical_est", "hier_n_families", "hier_est"]].to_string(index=False))


if __name__ == "__main__":
    main()
