#!/usr/bin/env python3
"""Atlas-381 Programme — Stage 5: Full 8-Horizon Ladder & Universal Timescale Crossovers (Section 4).

Evaluates the complete 8-horizon spreading ladder D/mu in {1, 2, 5, 10, 20, 50, 100, 200}
at p = 0.20 across ALL eligible networks of the frozen 381-network structural Atlas cohort
using identical strict-time matched (window, source) pairs and identical timestamp-shuffled
references for Monte Carlo SI, Exact 2-hop, frozen Cap-4, and strict-time DMP.

Classifies every network into the 6 canonical regimes:
  1. ``accel_to_supp`` (forward crossover)
  2. ``supp_to_accel`` (reverse crossover)
  3. ``persistent_accel``
  4. ``persistent_supp``
  5. ``multiple_crossovers``
  6. ``unresolved`` (insufficient horizon coverage or statistical resolution)

Estimates crossover horizon D* with parametric MC-uncertainty intervals, benchmarks
Exact 2-hop, frozen Cap-4, and DMP (precision, recall, missed/spurious crossovers,
direction accuracy, log10(D*/mu) error), and reports BOTH the strictly balanced
8-horizon cohort AND maximum available cohort per horizon (at network & family-weighted
levels).

Outputs:
    data/atlas381_crossovers.csv
    data/atlas381_horizon_ladder_curves.csv
    data/atlas381_crossovers_summary.json
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import math
import multiprocessing as mp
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

from atlas_contiguous import (  # noqa: E402
    load_fast_contiguous_csr,
)
from exp_atlas381_stage2_spreading import (  # noqa: E402
    MAX_PAIR_OPS,
    _eval_single_condition,
)
from temporal_curvature.paths import get_paths  # noqa: E402
from temporal_curvature.shards import compute_mu, timestamp_shuffle  # noqa: E402
from temporal_curvature.strict_time import (  # noqa: E402
    contagion_simple_strict,
    exact_twohop_and_bounds_strict,
    temporal_dmp_si_strict,
)

SEED = 20261212
HORIZON_LADDER = [1.0, 2.0, 5.0, 10.0, 20.0, 50.0, 100.0, 200.0]
P_PRIMARY = 0.20


def _classify_trajectory(
    ds: np.ndarray,
    vals: np.ndarray,
    ses: np.ndarray | None = None,
    seed: int = SEED,
) -> dict[str, Any]:
    """Classify one network's horizon curve into the 6 canonical regimes + D* & uncertainty."""
    m = np.isfinite(ds) & np.isfinite(vals)
    ds = ds[m]
    vals = vals[m]
    ses_v = ses[m] if ses is not None else None
    n_h = int(len(ds))
    if n_h < 4:
        return {
            "regime": "unresolved",
            "n_horizons": n_h,
            "n_up": 0,
            "n_down": 0,
            "has_forward_cross": 0,
            "has_reverse_cross": 0,
            "Dstar": float("nan"),
            "Dstar_ci_lo": float("nan"),
            "Dstar_ci_hi": float("nan"),
            "log10_Dstar_se": float("nan"),
        }
    order = np.argsort(ds)
    ds = ds[order]
    vals = vals[order]
    if ses_v is not None:
        ses_v = ses_v[order]

    # Check statistical resolution when MC SE is provided: if every horizon is within 1.5*SE of zero AND |val| < 0.015
    if ses_v is not None:
        z_max = float(np.max(np.abs(vals) / np.maximum(ses_v, 1e-6)))
        if z_max < 1.5 and float(np.max(np.abs(vals))) < 0.015:
            return {
                "regime": "unresolved",
                "n_horizons": n_h,
                "n_up": 0,
                "n_down": 0,
                "has_forward_cross": 0,
                "has_reverse_cross": 0,
                "Dstar": float("nan"),
                "Dstar_ci_lo": float("nan"),
                "Dstar_ci_hi": float("nan"),
                "log10_Dstar_se": float("nan"),
            }

    def _find_crossings(v_arr: np.ndarray) -> tuple[list[float], list[float]]:
        ups: list[float] = []
        dns: list[float] = []
        for i in range(len(v_arr) - 1):
            v0, v1 = float(v_arr[i]), float(v_arr[i + 1])
            if v0 < 0.0 and v1 > 0.0:
                w = -v0 / (v1 - v0)
                ups.append(10.0 ** (math.log10(ds[i]) + w * (math.log10(ds[i + 1]) - math.log10(ds[i]))))
            elif v0 > 0.0 and v1 < 0.0:
                w = v0 / (v0 - v1)
                dns.append(10.0 ** (math.log10(ds[i]) + w * (math.log10(ds[i + 1]) - math.log10(ds[i]))))
        return ups, dns

    up_c, dn_c = _find_crossings(vals)
    n_tot = len(up_c) + len(dn_c)
    if n_tot == 0:
        regime = "persistent_supp" if float(np.mean(vals)) >= 0.0 else "persistent_accel"
        dstar = float("nan")
    elif n_tot == 1:
        if len(up_c) == 1:
            regime = "accel_to_supp"
            dstar = up_c[0]
        else:
            regime = "supp_to_accel"
            dstar = dn_c[0]
    else:
        regime = "multiple_crossovers"
        dstar = up_c[0] if up_c else dn_c[0]

    # Parametric MC uncertainty on D* when ses are available and a crossing was detected
    d_lo = d_hi = l10_se = float("nan")
    if ses_v is not None and np.isfinite(dstar) and (len(up_c) > 0 or len(dn_c) > 0):
        rng = np.random.default_rng(seed)
        draws_l10: list[float] = []
        want_up = len(up_c) > 0
        for _ in range(400):
            vp = vals + rng.normal(0.0, np.maximum(ses_v, 1e-9))
            u_p, d_p = _find_crossings(vp)
            cand = u_p if want_up else d_p
            if cand:
                draws_l10.append(math.log10(cand[0]))
        if len(draws_l10) >= 20:
            arr_l = np.asarray(draws_l10, dtype=float)
            d_lo = float(10.0 ** np.quantile(arr_l, 0.025))
            d_hi = float(10.0 ** np.quantile(arr_l, 0.975))
            l10_se = float(np.std(arr_l, ddof=1))

    return {
        "regime": regime,
        "n_horizons": n_h,
        "n_up": int(len(up_c)),
        "n_down": int(len(dn_c)),
        "has_forward_cross": int(len(up_c) > 0),
        "has_reverse_cross": int(len(dn_c) > 0),
        "Dstar": dstar,
        "Dstar_ci_lo": d_lo,
        "Dstar_ci_hi": d_hi,
        "log10_Dstar_se": l10_se,
    }


def _worker_network_ladder(task: dict[str, Any]) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    did = task["dataset_id"]
    base_meta = {
        "dataset_id": did,
        "canonical_family_id": task["canonical_family_id"],
        "mirror_dedup_family_id": task["mirror_dedup_family_id"],
        "canonical_domain": task["canonical_domain"],
        "region_k9": int(task["region_k9"]),
        "region_k8": int(task["region_k8"]),
        "legacy_vs_new_stratum": task["legacy_vs_new_stratum"],
        "is_cohort_canonical_rep": bool(task["is_cohort_canonical_rep"]),
        "native_representation": task["native_representation"],
        "seed": SEED,
    }

    if task["elig_crossovers_8h"] != "eligible":
        return {
            **base_meta,
            "status": task["elig_crossovers_8h"],
            "reason": task["reason_crossovers_8h"],
            "obs_regime": "unresolved",
            "n_horizons_evaluated": 0,
            "has_all_8_horizons": False,
        }, []

    path = Path(task["atlas_dir"]) / str(task["local_npz_relpath"])
    # Predetermined budget upgrade to 400k if full span supports 200*mu while 150k block span < 200*mu
    e_budget = 150_000
    if (
        float(task.get("block_span_over_mu", 0.0) or 0.0) < 205.0
        and float(task.get("full_span_over_mu", 0.0) or 0.0) >= 205.0
        and int(task.get("shard_size_bytes", 0) or 0) <= 200_000_000
    ):
        e_budget = 400_000

    loaded = load_fast_contiguous_csr(path, max_events=e_budget)
    if loaded is None:
        return {
            **base_meta,
            "status": "computationally_unresolved",
            "reason": "loader_returned_none",
            "obs_regime": "unresolved",
            "n_horizons_evaluated": 0,
            "has_all_8_horizons": False,
        }, []

    t_arr = np.asarray(loaded["time"], dtype=np.float64)
    ptr_arr = np.asarray(loaded["ptr"], dtype=np.int64)
    flat_arr = np.asarray(loaded["flat"], dtype=np.int64)
    n = int(loaded["n"])
    mu = float(compute_mu(t_arr, ptr_arr, flat_arr))
    if not (np.isfinite(mu) and mu > 0):
        return {
            **base_meta,
            "status": "incompatible_event_representation",
            "reason": "invalid_mu",
            "obs_regime": "unresolved",
            "n_horizons_evaluated": 0,
            "has_all_8_horizons": False,
        }, []

    dur = float(t_arr[-1] - t_arr[0])
    shufs = [timestamp_shuffle(t_arr, ptr_arr, flat_arr, seed=SEED + 7 + 101 * r_i) for r_i in range(3)]

    curve_rows: list[dict[str, Any]] = []
    wall_cap = time.perf_counter() + 180.0
    any_timeout = False

    for d_mult in HORIZON_LADDER:
        if dur < d_mult * mu * 1.02:
            continue
        if time.perf_counter() > wall_cap:
            any_timeout = True
            break
        r = _eval_single_condition(
            t_arr, ptr_arr, flat_arr, n, mu, shufs,
            d_mult=d_mult, p=P_PRIMARY,
            n_win=20, n_src=6,
            mc_init=15, mc_max=45,
            rel_se_target=0.02,
            seed=SEED,
            wall_deadline=min(wall_cap, time.perf_counter() + 45.0),
            track_memory=False,
        )
        if r.get("status") == "evaluated":
            curve_rows.append({
                **base_meta,
                "event_budget_used": e_budget,
                "block_nodes": n,
                "block_events": int(len(t_arr)),
                "D_over_mu": float(d_mult),
                "p": P_PRIMARY,
                "N_mc_orig": r["N_mc_orig"], "N_mc_shuf": r["N_mc_shuf"],
                "N_mc_se_orig": r["N_mc_se_orig"], "N_mc_se_shuf": r["N_mc_se_shuf"],
                "N2_exact_orig": r["N2_exact_orig"], "N2_exact_shuf": r["N2_exact_shuf"],
                "N_cap4_orig": r["N_cap4_orig"], "N_cap4_shuf": r["N_cap4_shuf"],
                "N_dmp_orig": r["N_dmp_orig"], "N_dmp_shuf": r["N_dmp_shuf"],
                "N_ub_tight_orig": r["N_ub_tight_orig"], "N_ub_tight_shuf": r["N_ub_tight_shuf"],
                "delta_mc": r["delta_mc"],
                "delta_mc_se": r["delta_mc_se"],
                "delta_2hop": r["delta_2hop"],
                "delta_cap4": r["delta_cap4"],
                "delta_dmp": r["delta_dmp"],
                "certified_sign": r["certified_sign"],
                "cert_outcome": r["cert_outcome"],
                "all_checks_pass": r["all_checks_pass"],
            })
        elif r.get("status") == "computationally_unresolved":
            any_timeout = True
            break

    return summarize_ladder(base_meta, e_budget, curve_rows, any_timeout)


def summarize_ladder(base_meta, e_budget, curve_rows, any_timeout=False):
    """Apply the same four-point rule to original and resumed curves."""
    if len(curve_rows) < 4:
        return {
            **base_meta,
            "event_budget_used": e_budget,
            "status": "computationally_unresolved" if any_timeout else "statistically_ineligible",
            "reason": "timeout_during_ladder" if any_timeout else f"only_{len(curve_rows)}_horizons_evaluated",
            "obs_regime": "unresolved",
            "n_horizons_evaluated": int(len(curve_rows)),
            "has_all_8_horizons": False,
        }, curve_rows

    cdf = pd.DataFrame(curve_rows).sort_values("D_over_mu")
    ds = cdf["D_over_mu"].to_numpy(float)
    obs_c = _classify_trajectory(ds, cdf["delta_mc"].to_numpy(float), cdf["delta_mc_se"].to_numpy(float), seed=SEED + 1)
    ex_c = _classify_trajectory(ds, cdf["delta_2hop"].to_numpy(float))
    c4_c = _classify_trajectory(ds, cdf["delta_cap4"].to_numpy(float))
    dmp_c = _classify_trajectory(ds, cdf["delta_dmp"].to_numpy(float))

    # Endpoint values (for balanced 8-horizon endpoint shift analysis)
    val_d1 = float(cdf.loc[cdf["D_over_mu"] == 1.0, "delta_mc"].iloc[0]) if (cdf["D_over_mu"] == 1.0).any() else float("nan")
    val_d200 = float(cdf.loc[cdf["D_over_mu"] == 200.0, "delta_mc"].iloc[0]) if (cdf["D_over_mu"] == 200.0).any() else float("nan")

    row_out = {
        **base_meta,
        "event_budget_used": e_budget,
        "status": "evaluated",
        "reason": "ok",
        "n_horizons_evaluated": int(len(cdf)),
        "min_horizon_evaluated": float(ds.min()),
        "max_horizon_evaluated": float(ds.max()),
        "has_all_8_horizons": bool(len(cdf) == 8),
        "delta_mc_d1": val_d1,
        "delta_mc_d200": val_d200,
        "obs_regime": obs_c["regime"],
        "obs_has_forward": obs_c["has_forward_cross"],
        "obs_has_reverse": obs_c["has_reverse_cross"],
        "obs_Dstar": obs_c["Dstar"],
        "obs_Dstar_ci_lo": obs_c["Dstar_ci_lo"],
        "obs_Dstar_ci_hi": obs_c["Dstar_ci_hi"],
        "obs_log10_Dstar_se": obs_c["log10_Dstar_se"],
        "exact2hop_regime": ex_c["regime"],
        "exact2hop_has_forward": ex_c["has_forward_cross"],
        "exact2hop_has_reverse": ex_c["has_reverse_cross"],
        "exact2hop_Dstar": ex_c["Dstar"],
        "cap4_regime": c4_c["regime"],
        "cap4_has_forward": c4_c["has_forward_cross"],
        "cap4_has_reverse": c4_c["has_reverse_cross"],
        "cap4_Dstar": c4_c["Dstar"],
        "dmp_regime": dmp_c["regime"],
        "dmp_has_forward": dmp_c["has_forward_cross"],
        "dmp_has_reverse": dmp_c["has_reverse_cross"],
        "dmp_Dstar": dmp_c["Dstar"],
    }
    return row_out, curve_rows


def _eval_crossover_predictor(df: pd.DataFrame, prefix: str) -> dict[str, Any]:
    """Precision, recall, missed/spurious crossovers, direction accuracy & log10(D*) error."""
    ev = df[df["status"] == "evaluated"].copy()
    y_true = ev["obs_has_forward"].to_numpy(int)
    y_pred = ev[f"{prefix}_has_forward"].to_numpy(int)
    tp = int(((y_true == 1) & (y_pred == 1)).sum())
    fn = int(((y_true == 1) & (y_pred == 0)).sum())
    fp = int(((y_true == 0) & (y_pred == 1)).sum())
    tn = int(((y_true == 0) & (y_pred == 0)).sum())
    prec = tp / max(1, tp + fp)
    rec = tp / max(1, tp + fn)
    f1 = 2 * prec * rec / max(1e-12, prec + rec)
    bacc = 0.5 * (tp / max(1, tp + fn) + tn / max(1, tn + fp))

    # Crossover direction accuracy among single-crossover cases detected by both obs and model
    both_single = ev[
        ev["obs_regime"].isin(["accel_to_supp", "supp_to_accel"])
        & ev[f"{prefix}_regime"].isin(["accel_to_supp", "supp_to_accel"])
    ]
    dir_acc = float((both_single["obs_regime"] == both_single[f"{prefix}_regime"]).mean()) if len(both_single) else float("nan")

    # D* accuracy on forward-crossover true positives
    matched = ev[(ev["obs_has_forward"] == 1) & (ev[f"{prefix}_has_forward"] == 1)].dropna(subset=["obs_Dstar", f"{prefix}_Dstar"])
    if len(matched) >= 3:
        x = np.log10(matched[f"{prefix}_Dstar"].to_numpy(float))
        y = np.log10(matched["obs_Dstar"].to_numpy(float))
        r_log = float(stats.pearsonr(x, y).statistic)
        rho_log = float(stats.spearmanr(x, y).statistic)
        mae_dex = float(np.mean(np.abs(x - y)))
        rmse_dex = float(np.sqrt(np.mean((x - y) ** 2)))
        med_fac = float(np.median(10.0 ** np.abs(x - y)))
    else:
        r_log = rho_log = mae_dex = rmse_dex = med_fac = float("nan")

    return {
        "n_evaluated": int(len(ev)),
        "TP": tp, "FN_missed": fn, "FP_spurious": fp, "TN": tn,
        "precision": prec, "recall": rec, "F1": f1, "balanced_acc": bacc,
        "n_both_single_crossover": int(len(both_single)),
        "direction_accuracy": dir_acc,
        "n_matched_forward_Dstar": int(len(matched)),
        "log10_Dstar_r": r_log,
        "log10_Dstar_rho": rho_log,
        "log10_Dstar_mae_dex": mae_dex,
        "log10_Dstar_rmse_dex": rmse_dex,
        "median_factor_error": med_fac,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Atlas-381 Stage 5: Full 8-Horizon Ladder & Crossovers.")
    parser.add_argument("--atlas-dir", type=Path, default=None)
    parser.add_argument("--workers", type=int, default=24)
    args = parser.parse_args()

    t0 = time.time()
    atlas_dir = args.atlas_dir or get_paths().atlas_dir
    data_dir = REPO_ROOT / "data"
    elig = pd.read_csv(data_dir / "atlas381_eligibility.csv")
    assert len(elig) == 381

    # Warm up Numba JIT
    _t = np.array([0.0, 1.0, 2.0], dtype=np.float64)
    _p = np.array([0, 2, 4, 6], dtype=np.int64)
    _f = np.array([0, 1, 1, 2, 1, 2], dtype=np.int64)
    exact_twohop_and_bounds_strict(_t, _p, _f, 3, 5.0, 0, 0.2, MAX_PAIR_OPS)
    temporal_dmp_si_strict(_t, _p, _f, 3, 5.0, 0, 0.2, MAX_PAIR_OPS)
    contagion_simple_strict(_t, _p, _f, 3, 0.2, 5.0, 0, 1)

    tasks = []
    for _, r in elig.iterrows():
        b_mu = float(r["block_mu"]) if pd.notna(r["block_mu"]) else float("nan")
        v_span = float(r["verified_span"]) if pd.notna(r["verified_span"]) else 0.0
        tasks.append({
            "dataset_id": str(r["dataset_id"]),
            "canonical_family_id": str(r["canonical_family_id"]),
            "mirror_dedup_family_id": str(r["mirror_dedup_family_id"]),
            "canonical_domain": str(r["canonical_domain"]),
            "region_k9": int(r["region_k9"]),
            "region_k8": int(r["region_k8"]),
            "legacy_vs_new_stratum": str(r["legacy_vs_new_stratum"]),
            "is_cohort_canonical_rep": bool(r["is_cohort_canonical_rep"]),
            "native_representation": str(r["native_representation"]),
            "elig_crossovers_8h": str(r["elig_crossovers_8h"]),
            "reason_crossovers_8h": str(r["reason_crossovers_8h"]),
            "block_span_over_mu": float(r["block_span_over_mu"]) if pd.notna(r["block_span_over_mu"]) else 0.0,
            "full_span_over_mu": (v_span / b_mu) if (np.isfinite(b_mu) and b_mu > 0) else 0.0,
            "shard_size_bytes": int(r["shard_size_bytes"]) if pd.notna(r["shard_size_bytes"]) else 0,
            "local_npz_relpath": str(r["local_npz_relpath"]) if pd.notna(r["local_npz_relpath"]) else "",
            "atlas_dir": str(atlas_dir),
        })

    print(f"[Stage 5] Running full 8-horizon spreading ladder across 381 networks ({args.workers} workers)...", flush=True)
    ctx = mp.get_context("spawn")
    cross_rows: list[dict[str, Any]] = []
    curve_all: list[dict[str, Any]] = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        futs = {ex.submit(_worker_network_ladder, tk): tk for tk in tasks}
        done_c = 0
        for fut in concurrent.futures.as_completed(futs):
            tk = futs[fut]
            done_c += 1
            try:
                cr, cv = fut.result(timeout=300)
                cross_rows.append(cr)
                curve_all.extend(cv)
            except Exception as exc:
                cross_rows.append({
                    "dataset_id": tk["dataset_id"],
                    "canonical_family_id": tk["canonical_family_id"],
                    "canonical_domain": tk["canonical_domain"],
                    "region_k9": tk["region_k9"],
                    "status": "computationally_unresolved",
                    "reason": f"worker_exception:{type(exc).__name__}",
                    "obs_regime": "unresolved",
                    "n_horizons_evaluated": 0,
                    "has_all_8_horizons": False,
                })
            if done_c % 50 == 0 or done_c == len(tasks):
                print(f"  [Stage 5] Completed {done_c}/{len(tasks)} networks ({time.time()-t0:.1f}s)", flush=True)

    cdf_out = pd.DataFrame(cross_rows).sort_values("dataset_id").reset_index(drop=True)
    curves_df = pd.DataFrame(curve_all).sort_values(["dataset_id", "D_over_mu"]).reset_index(drop=True)
    cdf_out.to_csv(data_dir / "atlas381_crossovers.csv", index=False)
    curves_df.to_csv(data_dir / "atlas381_horizon_ladder_curves.csv", index=False)

    # Summarize BOTH maximum-available cohort per horizon AND strictly balanced 8-horizon cohort!
    ev_c = cdf_out[cdf_out["status"] == "evaluated"].copy()
    bal8_ids = set(ev_c[ev_c["has_all_8_horizons"] == True]["dataset_id"])

    def _horizon_profile(sub_curves: pd.DataFrame) -> dict[str, Any]:
        out_h = {}
        for dm, g in sub_curves.groupby("D_over_mu"):
            w = 1.0 / g.groupby("canonical_family_id")["dataset_id"].transform("count")
            w = w / w.sum()
            out_h[f"D{int(dm)}"] = {
                "n_networks": int(len(g)),
                "n_families": int(g["canonical_family_id"].nunique()),
                "obs_frac_suppressed_net": float((g["delta_mc"] > 0).mean()),
                "obs_frac_suppressed_famw": float(np.sum(w * (g["delta_mc"] > 0).to_numpy(float))),
                "obs_median_delta_mc": float(g["delta_mc"].median()),
                "exact2hop_frac_suppressed_net": float((g["delta_2hop"] > 0).mean()),
                "cap4_frac_suppressed_net": float((g["delta_cap4"] > 0).mean()),
                "dmp_frac_suppressed_net": float((g["delta_dmp"] > 0).mean()),
                "cert_coverage_net": float((g["certified_sign"] != 0).mean()),
            }
        return out_h

    max_avail_prof = _horizon_profile(curves_df)
    bal8_curves = curves_df[curves_df["dataset_id"].isin(bal8_ids)].copy()
    bal8_prof = _horizon_profile(bal8_curves)

    # Balanced-8 endpoint reversal test (1*mu -> 200*mu)
    b8_sub = ev_c[ev_c["has_all_8_horizons"] == True].copy()
    up_end = int(((b8_sub["delta_mc_d1"] < 0) & (b8_sub["delta_mc_d200"] > 0)).sum())
    dn_end = int(((b8_sub["delta_mc_d1"] > 0) & (b8_sub["delta_mc_d200"] < 0)).sum())
    p_end = float(stats.binomtest(up_end, up_end + dn_end, 0.5).pvalue) if (up_end + dn_end) > 0 else 1.0

    # Common matched forward-crossover cohort (all 3 models detect forward crossing)
    common_m = ev_c[
        (ev_c["obs_has_forward"] == 1)
        & (ev_c["exact2hop_has_forward"] == 1)
        & (ev_c["cap4_has_forward"] == 1)
        & (ev_c["dmp_has_forward"] == 1)
    ].dropna(subset=["obs_Dstar", "exact2hop_Dstar", "cap4_Dstar", "dmp_Dstar"])
    common_cmp = {"n_common_forward_crossovers": int(len(common_m))}
    if len(common_m) >= 3:
        y_c = np.log10(common_m["obs_Dstar"].to_numpy(float))
        for mlabel, col in [("Exact_2hop", "exact2hop_Dstar"), ("Cap4_frozen", "cap4_Dstar"), ("DMP_strict", "dmp_Dstar")]:
            x_c = np.log10(common_m[col].to_numpy(float))
            common_cmp[mlabel] = {
                "log10_r": float(stats.pearsonr(x_c, y_c).statistic),
                "log10_rho": float(stats.spearmanr(x_c, y_c).statistic),
                "mae_dex": float(np.mean(np.abs(x_c - y_c))),
                "med_factor": float(np.median(10.0 ** np.abs(x_c - y_c))),
            }

    summary = {
        "elapsed_sec": round(time.time() - t0, 2),
        "status_counts": {str(k): int(v) for k, v in cdf_out["status"].value_counts().items()},
        "n_evaluated_networks": int(len(ev_c)),
        "n_evaluated_families": int(ev_c["canonical_family_id"].nunique()),
        "obs_regime_counts_all_evaluated": {str(k): int(v) for k, v in ev_c["obs_regime"].value_counts().items()},
        "balanced_8h_n_networks": int(len(b8_sub)),
        "balanced_8h_n_families": int(b8_sub["canonical_family_id"].nunique()),
        "balanced_8h_obs_regime_counts": {str(k): int(v) for k, v in b8_sub["obs_regime"].value_counts().items()},
        "balanced_8h_endpoint_reversals_1mu_to_200mu": {
            "accel_to_supp": up_end,
            "supp_to_accel": dn_end,
            "exact_binomial_p": p_end,
        },
        "horizon_profile_max_available": max_avail_prof,
        "horizon_profile_balanced_8h": bal8_prof,
        "predictors_all_evaluated": {
            "Exact_2hop": _eval_crossover_predictor(ev_c, "exact2hop"),
            "Cap4_frozen": _eval_crossover_predictor(ev_c, "cap4"),
            "DMP_strict": _eval_crossover_predictor(ev_c, "dmp"),
        },
        "predictors_balanced_8h": {
            "Exact_2hop": _eval_crossover_predictor(b8_sub, "exact2hop"),
            "Cap4_frozen": _eval_crossover_predictor(b8_sub, "cap4"),
            "DMP_strict": _eval_crossover_predictor(b8_sub, "dmp"),
        },
        "common_matched_Dstar_head_to_head": common_cmp,
    }
    with open(data_dir / "atlas381_crossovers_summary.json", "w") as f:
        json.dump(summary, f, indent=2)

    print(f"\n[Stage 5] ALL DONE in {time.time()-t0:.1f}s!", flush=True)
    print(f"  Evaluated: {len(ev_c)} nets ({ev_c['canonical_family_id'].nunique()} fam) | Balanced 8h: {len(b8_sub)} nets ({b8_sub['canonical_family_id'].nunique()} fam)")
    print(f"  All-evaluated regimes: {summary['obs_regime_counts_all_evaluated']}")
    print(f"  Balanced-8h regimes  : {summary['balanced_8h_obs_regime_counts']} | 1mu->200mu flips: {up_end}:{dn_end} (P={p_end:.2e})")
    for m_k, mv in summary["predictors_all_evaluated"].items():
        print(f"  {m_k:12s} | TP={mv['TP']} FN={mv['FN_missed']} FP={mv['FP_spurious']} TN={mv['TN']} | Prec={mv['precision']*100:.1f}% Rec={mv['recall']*100:.1f}% BalAcc={mv['balanced_acc']*100:.1f}% | log10 D* r={mv['log10_Dstar_r']:.3f} MAE={mv['log10_Dstar_mae_dex']:.3f} dex")


if __name__ == "__main__":
    main()
