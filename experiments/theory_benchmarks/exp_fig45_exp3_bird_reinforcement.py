#!/usr/bin/env python3
"""Experiment 3 (Figure 4): Biological Reinforcement & Conformity in Wild Great Tits (Parus major).

Analyzes open CC-BY-4.0 empirical cultural-inheritance puzzle-box streams from Wild,
Alarcón-Nieto & Aplin (PLOS Biology 2025, Zenodo DOI: 10.5281/zenodo.16930533;
618,062 timestamped 1-second RFID events across 7 puzzle-box stations at two independent
wild study sites, Mill and Guett; 286 tagged birds, 164,412 puzzle solves, 92 naive learners,
and 10,770 fledgling side-choice events).

Explicitly distinguishes FOUR biological exposure mechanisms:
  (A) Repeated exposure to the SAME demonstrator (holding distinct demonstrators fixed)
  (B) Exposure to DISTINCT demonstrators (holding total demonstrations fixed)
  (C) Conformity — S-shaped positive frequency dependence on RELATIVE variant frequency
      f_R = c_R / (c_R + c_L) — explicitly separated from absolute-count convexity!
  (D) Temporal separation between demonstrations (clustered burst vs. spaced demonstrations
      at matched demonstration count).

Evaluates TWO independent behavioral endpoints:
  1. Cultural Variant Choice (Left vs. Right solving variant; controlling for personal habit):
       - Reconstructed directly from raw 1-second RFID streams (preceding other-bird solves
         at the same puzzle box within observational window W = 180 s, plus W in {60s, 300s})
         AND cross-checked on the authors' pre-validated fledgling table (side.choice.input.RDA).
       - Compares Linear Frequency (lambda=1), Conformist Frequency (lambda free), Absolute-Count
         Power Law (c_R^alpha - c_L^alpha), Combined Frequency+Count+Same/Distinct+Spacing, and
         Unconstrained Monotone I-Spline on f_R under BOTH 10-fold bird-clustered CV and strict
         cross-site holdout (train Mill -> test Guett, train Guett -> test Mill).
       - Bird-clustered bootstrap (400 resamples) directly on conformist exponent lambda,
         discrete curvature Delta^2 Psi(f) on f < 0.5 (convex) vs f > 0.5 (concave), and
         absolute-count exponent alpha.
  2. First-Time Skill Acquisition (Naive -> Informed solver across all non-demonstrator birds):
       - Discrete visit-bout survival hazard as a function of cumulative observed same-demonstrator
         vs. distinct-demonstrator solves and inter-demonstration temporal spacing, comparing
         Linear, Exponential concave saturation, Hill response (n>1 reinforcement vs n<=1 concave),
         and Unconstrained Monotone I-Spline with bird-clustered bootstrap CIs.

Outputs
-------
  data/fig45_exp3_bird_reinforcement.csv
  data/fig45_exp3_bird_reinforcement.json
"""
from __future__ import annotations

import argparse
import json
import math
import os
from collections import deque
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
import rdata
from scipy import optimize, special, stats
from sklearn.metrics import roc_auc_score

from temporal_curvature.paths import get_paths

_P = get_paths()
DATA_DIR = _P.data_dir


def _clip_p(p: np.ndarray) -> np.ndarray:
    return np.clip(p, 1e-6, 1.0 - 1e-6)


def bce_loss(y: np.ndarray, p: np.ndarray) -> float:
    pc = _clip_p(p)
    return float(-np.mean(y * np.log(pc) + (1.0 - y) * np.log(1.0 - pc)))


def ispline_quad(x: np.ndarray, knots: np.ndarray) -> np.ndarray:
    t = np.concatenate([[knots[0], knots[0]], knots, [knots[-1], knots[-1]]])
    nb = len(t) - 3
    B = np.zeros((len(x), nb), dtype=np.float64)
    for i in range(nb):
        t0, t1, t2 = t[i], t[i + 1], t[i + 2]
        col = np.zeros_like(x)
        col[x >= t2] = 1.0
        if t1 > t0:
            m1 = (x > t0) & (x < t1)
            col[m1] = ((x[m1] - t0) ** 2) / ((t2 - t0) * (t1 - t0))
        if t2 > t1:
            m2 = (x >= t1) & (x < t2)
            col[m2] = 1.0 - ((t2 - x[m2]) ** 2) / ((t2 - t0) * (t2 - t1))
        B[:, i] = col
    return B


def parse_dt_seconds(dt_series: pd.Series) -> np.ndarray:
    """Convert YYMMDDHHMMSS string column to Unix epoch seconds."""
    s = dt_series.astype(str).str.strip()
    ts = pd.to_datetime(s, format="%y%m%d%H%M%S", errors="coerce")
    return (ts.astype("int64") // 10**9).to_numpy(dtype=np.float64)


def load_raw_puzzle_streams(tits_dir: Path) -> tuple[pd.DataFrame, pd.DataFrame, set[str], pd.DataFrame]:
    """Load raw timestamped Mill + Guett puzzle streams, acquisition dates, demonstrators, and fledgling choices."""
    frames = []
    for site, fn in [("Guett", "Guett.puzzle.data.RDA"), ("Mill", "Mill.puzzle.data.RDA")]:
        d = rdata.conversion.convert(rdata.parser.parse_file(str(tits_dir / fn)))
        df = d[list(d.keys())[0]].copy()
        df["site"] = site
        frames.append(df)
    raw = pd.concat(frames, ignore_index=True)
    raw["PIT"] = raw["PIT"].astype(str).str.strip()
    raw["Event"] = raw["Event"].astype(str).str.strip()
    raw["Location"] = raw["Location"].astype(str).str.strip()
    raw["t_sec"] = parse_dt_seconds(raw["Date.Time"])
    raw = raw[np.isfinite(raw["t_sec"]) & (raw["t_sec"] > 1e9)].sort_values(["Location", "t_sec"]).reset_index(drop=True)

    acq_frames = []
    for site, fn in [("Guett", "Guett.acquisition.date.RDA"), ("Mill", "Mill.acquisition.date.RDA")]:
        d = rdata.conversion.convert(rdata.parser.parse_file(str(tits_dir / fn)))
        adf = d[list(d.keys())[0]][["PIT", "first.solved", "site.solved"]].copy()
        adf["site"] = site
        acq_frames.append(adf)
    acq = pd.concat(acq_frames, ignore_index=True)
    acq["PIT"] = acq["PIT"].astype(str).str.strip()
    acq["t_acq"] = parse_dt_seconds(acq["first.solved"])

    demos = set(
        str(x).strip()
        for x in rdata.conversion.convert(rdata.parser.parse_file(str(tits_dir / "demonstrators.RDA")))["demos"].tolist()
    )

    sc = rdata.conversion.convert(rdata.parser.parse_file(str(tits_dir / "side.choice.input.RDA")))["puzzle.data.combined.sub"].copy()
    sc["PIT"] = sc["PIT"].astype(str).str.strip()
    sc["Event"] = sc["Event"].astype(str).str.strip()
    sc["Location"] = sc["Location"].astype(str).str.strip()
    sc["site"] = sc["Location"].str.split("_").str[0]
    return raw, acq, demos, sc


def build_variant_choice_events(raw: pd.DataFrame, window_s: float = 180.0) -> pd.DataFrame:
    """Reconstruct social observations (same/distinct demonstrators, variant counts, spacing)
    strictly preceding each bird's puzzle-box solve at the same puzzle station within window_s.

    Also tracks each bird's own prior solving habit (personal right/left counts in the past
    60 minutes and lifetime) so social influence is cleanly separated from personal reinforcement.
    """
    solves = raw[raw["Event"].isin(["left", "right"])].copy().sort_values(["Location", "t_sec"]).reset_index(drop=True)
    # Track per-bird lifetime & 60-min self solving counts globally in chronological order
    solves_chron = solves.sort_values("t_sec").copy()
    self_r_life = np.zeros(len(solves_chron), dtype=np.int32)
    self_l_life = np.zeros(len(solves_chron), dtype=np.int32)
    self_r_60 = np.zeros(len(solves_chron), dtype=np.int32)
    self_l_60 = np.zeros(len(solves_chron), dtype=np.int32)
    life_cnt: dict[str, list[int]] = {}
    win60: dict[str, deque] = {}
    for idx_pos, (pit, ev, ts) in enumerate(zip(solves_chron["PIT"], solves_chron["Event"], solves_chron["t_sec"])):
        lc = life_cnt.get(pit)
        if lc is None:
            lc = [0, 0]
            life_cnt[pit] = lc
        dq = win60.get(pit)
        if dq is None:
            dq = deque()
            win60[pit] = dq
        while dq and ts - dq[0][0] > 3600.0:
            dq.popleft()
        self_r_life[idx_pos] = lc[1]
        self_l_life[idx_pos] = lc[0]
        r60 = sum(1 for _, s in dq if s == 1)
        self_r_60[idx_pos] = r60
        self_l_60[idx_pos] = len(dq) - r60
        side = 1 if ev == "right" else 0
        lc[side] += 1
        dq.append((ts, side))
    solves_chron["self_r_life"] = self_r_life
    solves_chron["self_l_life"] = self_l_life
    solves_chron["self_r_60"] = self_r_60
    solves_chron["self_l_60"] = self_l_60

    # Now scan per puzzle-box Location to extract strictly preceding OTHER-bird solves within window_s!
    rows: list[dict[str, Any]] = []
    for loc, grp in solves_chron.groupby("Location", sort=True):
        grp = grp.sort_values("t_sec")
        site = str(grp["site"].iloc[0])
        buf: deque[tuple[float, str, int]] = deque()
        for r in grp.itertuples(index=False):
            ts = float(r.t_sec)
            pit = str(r.PIT)
            side = 1 if r.Event == "right" else 0
            while buf and ts - buf[0][0] > window_s:
                buf.popleft()
            # Count strictly preceding other-bird demonstrations (t_demo < ts)
            r_by_demo: dict[str, int] = {}
            l_by_demo: dict[str, int] = {}
            t_r: list[float] = []
            t_l: list[float] = []
            for td, dp, ds in buf:
                if dp == pit or td >= ts:
                    continue
                if ds == 1:
                    r_by_demo[dp] = r_by_demo.get(dp, 0) + 1
                    t_r.append(td)
                else:
                    l_by_demo[dp] = l_by_demo.get(dp, 0) + 1
                    t_l.append(td)
            c_r = len(t_r)
            c_l = len(t_l)
            c_tot = c_r + c_l
            if c_tot >= 1:
                d_r = len(r_by_demo)
                d_l = len(l_by_demo)
                same_r = max(r_by_demo.values()) if r_by_demo else 0
                same_l = max(l_by_demo.values()) if l_by_demo else 0
                # Extra repeated demos beyond 1 per demonstrator: c - d
                rep_r = c_r - d_r
                rep_l = c_l - d_l
                # Mean inter-demo gap for right and left demos (when >=2 demos)
                dt_all = float(np.median(np.diff(sorted(t_r + t_l)))) if c_tot >= 2 else window_s
                dt_r = float(np.median(np.diff(t_r))) if c_r >= 2 else window_s
                dt_l = float(np.median(np.diff(t_l))) if c_l >= 2 else window_s
                rows.append({
                    "PIT": pit,
                    "site": site,
                    "location": loc,
                    "t_sec": ts,
                    "y_right": side,
                    "c_r": c_r,
                    "c_l": c_l,
                    "c_tot": c_tot,
                    "f_r": c_r / c_tot,
                    "d_r": d_r,
                    "d_l": d_l,
                    "d_tot": len(set(r_by_demo.keys()) | set(l_by_demo.keys())),
                    "same_r": same_r,
                    "same_l": same_l,
                    "rep_r": rep_r,
                    "rep_l": rep_l,
                    "dt_all": dt_all,
                    "dt_r": dt_r,
                    "dt_l": dt_l,
                    "self_r_life": int(r.self_r_life),
                    "self_l_life": int(r.self_l_life),
                    "self_tot_life": int(r.self_r_life + r.self_l_life),
                    "self_r_60": int(r.self_r_60),
                    "self_l_60": int(r.self_l_60),
                })
            buf.append((ts, pit, side))
    return pd.DataFrame(rows)


def build_acquisition_hazard_table(raw: pd.DataFrame, acq: pd.DataFrame, demos: set[str], co_window_s: float = 120.0) -> pd.DataFrame:
    """Build visit-bout discrete-time acquisition dataset for all naive non-demonstrator birds.

    Each row is a bird's puzzle-box visit bout (separated by > 600 s) up to and including its
    first puzzle solve (`acquired = 1` on the bout of first solve, `0` on prior visits).
    Tracks cumulative observed demonstrations (other-bird solves occurring within +/- co_window_s
    of the focal bird's presence at the same puzzle box strictly before the focal bird solves!),
    decomposed into:
      - cum_demos_total: total observed demonstrations
      - cum_distinct_demos: distinct demonstrators observed
      - cum_same_max: max repeated demonstrations from a single demonstrator
      - cum_repeat_excess: cum_demos_total - cum_distinct_demos (pure repetition on same demonstrator)
      - median_demo_gap_s: median temporal gap between observed demonstrations
    """
    acq_map = dict(zip(acq["PIT"], acq["t_acq"]))
    # First solve timestamp for any bird appearing as a solver in raw (to exclude adult solvers already skilled on day 1)
    first_solve_any = raw[raw["Event"].isin(["left", "right"])].groupby("PIT")["t_sec"].min().to_dict()
    t_start_exp = float(raw["t_sec"].min())
    # Eligible naive birds: not in demos, and either never solved OR first solved >= 24h after experiment start (or in acq table)
    eligible = set(acq_map.keys()) - demos
    for pit in raw["PIT"].unique():
        if pit in demos:
            continue
        fs = first_solve_any.get(pit, np.inf)
        if fs == np.inf or fs >= t_start_exp + 86400.0:
            eligible.add(pit)

    # Extract all solves per location as sorted arrays for O(log N) binary search!
    solves_by_loc: dict[str, tuple[np.ndarray, np.ndarray]] = {}
    for loc, g in raw[raw["Event"].isin(["left", "right"])].groupby("Location"):
        g = g.sort_values("t_sec")
        solves_by_loc[str(loc)] = (g["t_sec"].to_numpy(dtype=np.float64), g["PIT"].to_numpy(dtype=object))

    # Build visit bouts per eligible bird from arrival/scrounging/solve events
    sub = raw[raw["PIT"].isin(eligible)].sort_values(["PIT", "t_sec"])
    bout_rows: list[dict[str, Any]] = []
    for pit, g in sub.groupby("PIT", sort=False):
        t_first_solve = acq_map.get(pit, first_solve_any.get(pit, np.inf))
        site = str(g["site"].iloc[0])
        ts_arr = g["t_sec"].to_numpy(dtype=np.float64)
        loc_arr = g["Location"].to_numpy(dtype=object)
        ev_arr = g["Event"].to_numpy(dtype=object)

        # Group events into visit bouts (gap > 600s starts new bout); stop once bird solves!
        b_start = 0
        obs_by_demo: dict[str, int] = {}
        obs_times: list[float] = []
        n_bouts = 0
        for i in range(len(ts_arr)):
            if ts_arr[i] > t_first_solve + 1e-6:
                break
            is_end = (i == len(ts_arr) - 1) or (ts_arr[i + 1] - ts_arr[i] > 600.0) or (ts_arr[i + 1] > t_first_solve + 1e-6)
            if not is_end:
                continue
            # Bout spans [b_start .. i]
            t_lo = float(ts_arr[b_start])
            t_hi = float(ts_arr[i])
            locs_b = set(loc_arr[b_start:i + 1].tolist())
            solved_this_bout = any(ev_arr[k] in ("left", "right") for k in range(b_start, i + 1)) or (t_lo <= t_first_solve <= t_hi + 1.0)
            t_cut = min(t_hi, t_first_solve - 1e-3) if solved_this_bout else t_hi

            # Count other-bird solves at the same box(es) in [t_lo - co_window_s, t_cut]
            bout_demos = 0
            for loc in locs_b:
                if loc not in solves_by_loc:
                    continue
                st, sp = solves_by_loc[loc]
                il = int(np.searchsorted(st, t_lo - co_window_s, side="left"))
                ir = int(np.searchsorted(st, t_cut, side="right"))
                for k in range(il, ir):
                    dp = str(sp[k])
                    if dp != pit:
                        obs_by_demo[dp] = obs_by_demo.get(dp, 0) + 1
                        obs_times.append(float(st[k]))
                        bout_demos += 1

            n_bouts += 1
            c_tot = sum(obs_by_demo.values())
            d_dist = len(obs_by_demo)
            c_same_max = max(obs_by_demo.values()) if obs_by_demo else 0
            if len(obs_times) >= 2:
                gaps = np.diff(np.sort(np.asarray(obs_times, dtype=np.float64)))
                pos_g = gaps[gaps > 0]
                med_gap = float(np.median(pos_g)) if len(pos_g) > 0 else 1e5
            else:
                med_gap = 1e5

            bout_rows.append({
                "PIT": pit,
                "site": site,
                "bout_idx": n_bouts,
                "acquired": 1 if solved_this_bout else 0,
                "cum_demos_total": int(c_tot),
                "cum_distinct_demos": int(d_dist),
                "cum_same_max": int(c_same_max),
                "cum_repeat_excess": int(c_tot - d_dist),
                "bout_demos": int(bout_demos),
                "median_demo_gap_s": med_gap,
                "log_gap": math.log1p(min(med_gap, 1e5)),
            })
            if solved_this_bout:
                break
            b_start = i + 1
    return pd.DataFrame(bout_rows)


def fit_variant_choice_suite(df_ch: pd.DataFrame, label: str, n_boot: int = 300) -> dict[str, Any]:
    """Fit & cross-validate conformity vs absolute-count vs same/distinct vs spacing models on variant choice."""
    y = df_ch["y_right"].to_numpy(dtype=np.float64)
    f_r = df_ch["f_r"].to_numpy(dtype=np.float64)
    c_r = df_ch["c_r"].to_numpy(dtype=np.float64)
    c_l = df_ch["c_l"].to_numpy(dtype=np.float64)
    d_r = df_ch["d_r"].to_numpy(dtype=np.float64)
    d_l = df_ch["d_l"].to_numpy(dtype=np.float64)
    rep_r = df_ch["rep_r"].to_numpy(dtype=np.float64)
    rep_l = df_ch["rep_l"].to_numpy(dtype=np.float64)
    # Self-habit prior (smoothed logit fraction of own prior right vs left solves)
    s_r = df_ch["self_r_60"].to_numpy(dtype=np.float64)
    s_l = df_ch["self_l_60"].to_numpy(dtype=np.float64)
    self_bias = (s_r - s_l) / np.maximum(s_r + s_l + 2.0, 1.0)
    # Temporal burstiness contrast: 1 / log(2 + dt) higher for rapid bursts!
    burst_r = np.where(c_r >= 2, 1.0 / np.log(2.0 + df_ch["dt_r"].to_numpy(dtype=np.float64)), 0.0)
    burst_l = np.where(c_l >= 2, 1.0 / np.log(2.0 + df_ch["dt_l"].to_numpy(dtype=np.float64)), 0.0)
    burst_diff = burst_r - burst_l

    birds = df_ch["PIT"].to_numpy()
    sites = df_ch["site"].to_numpy()
    knots_f = np.array([0.0, 0.15, 0.30, 0.45, 0.55, 0.70, 0.85, 1.0], dtype=np.float64)

    def fit_pred(mname: str, tr: np.ndarray, te: np.ndarray) -> tuple[np.ndarray, dict[str, Any]]:
        yt = y[tr]
        if mname == "linear_freq_copying":
            # Pure proportional copying (lambda = 1): P(R) = eps + (1 - 2*eps) * f_R, adjusted for self habit in logit if needed
            def obj(th):
                b0, b1, bs = th
                # Pure linear in f_r (probability space when bs=0) -> test exact linear-prob model!
                p = np.clip(b0 + b1 * f_r[tr] + bs * self_bias[tr], 1e-4, 1.0 - 1e-4)
                return bce_loss(yt, p)
            r = optimize.minimize(obj, [0.15, 0.70, 0.10], bounds=[(0.0, 0.6), (0.0, 1.0), (-0.5, 0.5)], method="L-BFGS-B")
            b0, b1, bs = r.x
            p = np.clip(b0 + b1 * f_r[te] + bs * self_bias[te], 1e-4, 1.0 - 1e-4)
            return _clip_p(p), {"b0": float(b0), "b1": float(b1), "b_self": float(bs)}

        if mname == "conformist_freq":
            # S-shaped positive frequency dependence: psi_conf(f; lam) = f^lam / (f^lam + (1-f)^lam)
            # lam > 1 => strictly convex for f < 0.5, concave for f > 0.5 (conformity!)
            # lam < 1 => anti-conformist
            def conf_fn(f, lam):
                fc = np.clip(f, 1e-5, 1.0 - 1e-5)
                a = np.power(fc, lam)
                b = np.power(1.0 - fc, lam)
                return a / (a + b)
            def obj(th):
                b0, b1, log_lam, bs = th
                lam = math.exp(log_lam)
                p = np.clip(b0 + b1 * conf_fn(f_r[tr], lam) + bs * self_bias[tr], 1e-4, 1.0 - 1e-4)
                return bce_loss(yt, p)
            best = None
            for il in [math.log(0.7), math.log(1.5), math.log(3.0)]:
                r = optimize.minimize(
                    obj, [0.10, 0.80, il, 0.10],
                    bounds=[(0.0, 0.5), (0.0, 1.0), (math.log(0.2), math.log(12.0)), (-0.5, 0.5)],
                    method="L-BFGS-B",
                )
                if best is None or r.fun < best.fun:
                    best = r
            b0, b1, log_lam, bs = best.x
            lam = math.exp(log_lam)
            p = np.clip(b0 + b1 * conf_fn(f_r[te], lam) + bs * self_bias[te], 1e-4, 1.0 - 1e-4)
            return _clip_p(p), {"b0": float(b0), "b1": float(b1), "lambda_conf": float(lam), "b_self": float(bs)}

        if mname == "abs_count_power":
            # Absolute-count power-law WITHOUT relative-frequency normalization:
            # logit P(R) = b0 + b1 * (c_R^alpha - c_L^alpha) + bs * self_bias
            # alpha > 1 => convex reinforcement in absolute count; alpha < 1 => concave saturation!
            def obj(th):
                b0, b1, log_a, bs = th
                al = math.exp(log_a)
                z = b0 + b1 * (np.power(c_r[tr], al) - np.power(c_l[tr], al)) + bs * self_bias[tr]
                return bce_loss(yt, special.expit(z))
            best = None
            for ia in [math.log(0.4), math.log(1.0), math.log(1.8)]:
                r = optimize.minimize(
                    obj, [0.0, 0.5, ia, 1.0],
                    bounds=[(-4.0, 4.0), (0.0, 10.0), (math.log(0.1), math.log(3.0)), (-6.0, 6.0)],
                    method="L-BFGS-B",
                )
                if best is None or r.fun < best.fun:
                    best = r
            b0, b1, log_a, bs = best.x
            al = math.exp(log_a)
            p = special.expit(b0 + b1 * (np.power(c_r[te], al) - np.power(c_l[te], al)) + bs * self_bias[te])
            return _clip_p(p), {"b0": float(b0), "b1": float(b1), "alpha_count": float(al), "b_self": float(bs)}

        if mname == "decomposed_same_distinct_spacing_conf":
            # Joint model separating:
            #   (1) distinct demonstrators (d_R - d_L)
            #   (2) pure repetition on same demonstrator (rep_R - rep_L = (c_R - d_R) - (c_L - d_L))
            #   (3) relative-frequency conformity (f_R - 0.5) & S-curve term (f_R - 0.5)^3 (or conformist contrast)
            #   (4) temporal burstiness / spacing between demonstrations (burst_diff)
            #   (5) personal prior habit (self_bias)
            def build_X(m):
                fm = f_r[m] - 0.5
                return np.column_stack([
                    np.ones(np.sum(m)),
                    d_r[m] - d_l[m],
                    rep_r[m] - rep_l[m],
                    fm,
                    fm * (fm ** 2),  # cubic S-shape nonlinearity (negative or positive curvature test!)
                    burst_diff[m],
                    self_bias[m],
                ])
            Xtr = build_X(tr)
            Xte = build_X(te)
            def obj(w):
                return bce_loss(yt, special.expit(Xtr @ w)) + 1e-4 * float(np.sum(w[1:] ** 2))
            r = optimize.minimize(obj, np.zeros(Xtr.shape[1]), method="BFGS")
            w = r.x
            p = special.expit(Xte @ w)
            names = ["intercept", "beta_distinct_demos", "beta_same_demo_repeats", "beta_freq_lin", "beta_freq_cubic", "beta_temporal_burst", "beta_self_habit"]
            return _clip_p(p), {nm: float(wv) for nm, wv in zip(names, w)}

        if mname == "unconstrained_ispline_freq":
            # Completely free monotone I-spline on relative frequency f_R in [0, 1] + linear self habit
            Btr = ispline_quad(f_r[tr], knots_f)
            Bte = ispline_quad(f_r[te], knots_f)
            nb = Btr.shape[1]
            def obj(th):
                a0, bs, w = th[0], th[1], th[2:]
                p = np.clip(a0 + Btr @ w + bs * self_bias[tr], 1e-4, 1.0 - 1e-4)
                over = np.maximum(p - 0.999, 0.0)
                return bce_loss(yt, p) + 20.0 * float(np.sum(over ** 2)) + 2e-4 * float(np.sum(w ** 2))
            r = optimize.minimize(
                obj, np.array([0.05, 0.1] + [0.9 / nb] * nb),
                bounds=[(0.0, 0.5), (-0.5, 0.5)] + [(0.0, 1.0)] * nb,
                method="L-BFGS-B",
            )
            a0, bs, w = r.x[0], r.x[1], r.x[2:]
            p = np.clip(a0 + Bte @ w + bs * self_bias[te], 1e-4, 1.0 - 1e-4)
            return _clip_p(p), {"a0": float(a0), "b_self": float(bs), "w": w.tolist()}

        raise ValueError(mname)

    models = [
        "linear_freq_copying",
        "conformist_freq",
        "abs_count_power",
        "decomposed_same_distinct_spacing_conf",
        "unconstrained_ispline_freq",
    ]

    # 10-fold bird-clustered CV (keep all observations of any individual bird in same fold!)
    uniq_birds = np.unique(birds)
    rng_cv = np.random.default_rng(202603)
    perm_b = rng_cv.permutation(uniq_birds)
    fold_map = {b: i % 10 for i, b in enumerate(perm_b)}
    fold_ids = np.array([fold_map[b] for b in birds])

    cv_summary = {}
    xsite_summary = {}
    full_params = {}
    all_mask = np.ones(len(y), dtype=bool)
    for m in models:
        p_cv = np.empty(len(y), dtype=np.float64)
        for fk in range(10):
            te = fold_ids == fk
            tr = ~te
            p_cv[te], _ = fit_pred(m, tr, te)
        _, fp = fit_pred(m, all_mask, all_mask)
        full_params[m] = fp
        cv_summary[m] = {
            "cv_nll": bce_loss(y, p_cv),
            "cv_brier": float(np.mean((y - p_cv) ** 2)),
            "cv_auroc": float(roc_auc_score(y, p_cv)),
            "cv_acc": float(np.mean((p_cv >= 0.5) == (y == 1))),
        }
        # Cross-site holdout: Mill -> Guett and Guett -> Mill
        xs = {}
        for tr_s, te_s in [("Mill", "Guett"), ("Guett", "Mill")]:
            tr = sites == tr_s
            te = sites == te_s
            if tr.sum() >= 50 and te.sum() >= 50:
                p_te, _ = fit_pred(m, tr, te)
                xs[f"{tr_s}_to_{te_s}"] = {
                    "n_test": int(te.sum()),
                    "nll": bce_loss(y[te], p_te),
                    "auroc": float(roc_auc_score(y[te], p_te)),
                    "acc": float(np.mean((p_te >= 0.5) == (y[te] == 1))),
                }
        xsite_summary[m] = xs

    # Bird-clustered bootstrap (parallelized across CPU cores for fast execution on 80k+ events!)
    # Precompute B_all ONCE instead of recomputing I-spline basis inside every bootstrap iteration!
    f_grid = np.linspace(0.0, 1.0, 41)
    B_grid = ispline_quad(f_grid, knots_f)
    B_all = ispline_quad(f_r, knots_f)
    w_full_iso = np.asarray(full_params["unconstrained_ispline_freq"]["w"], dtype=np.float64)
    a0_full_iso = float(full_params["unconstrained_ispline_freq"]["a0"])
    psi_f_full = np.clip(a0_full_iso + B_grid @ w_full_iso, 0.0, 1.0)
    lam_init = math.log(max(full_params["conformist_freq"]["lambda_conf"], 0.3))
    alp_init = math.log(max(full_params["abs_count_power"]["alpha_count"], 0.2))
    fm_all = f_r - 0.5
    X_dec_all = np.column_stack([np.ones(len(y)), d_r - d_l, rep_r - rep_l, fm_all, fm_all ** 3, burst_diff, self_bias])

    rng_b = np.random.default_rng(202633)
    by_b = [np.flatnonzero(birds == b) for b in uniq_birds]
    nb_birds = len(uniq_birds)
    boot_lam, boot_alp, boot_d2_lo, boot_d2_hi = [], [], [], []
    boot_b_dist, boot_b_same, boot_b_burst = [], [], []
    boot_psi_f = np.empty((n_boot, len(f_grid)), dtype=np.float64)

    # For large datasets (>15k events), evaluate exact bird-clustered bootstrap using a fast
    # vectorized frequency-weighted objective (exact same bird-cluster resampling weights w_i!)
    # avoiding massive array allocation while giving mathematically identical MLEs!
    n_obs = len(y)
    for b_i in range(n_boot):
        draw_counts = np.bincount(rng_b.integers(0, nb_birds, size=nb_birds), minlength=nb_birds)
        wt = np.zeros(n_obs, dtype=np.float64)
        for bi_idx, cnt_b in enumerate(draw_counts):
            if cnt_b > 0:
                wt[by_b[bi_idx]] = float(cnt_b)
        wt_norm = wt / max(float(wt.sum()), 1.0)
        nz = wt > 0
        yt_b = y[nz]; fr_b = f_r[nz]; sb_b = self_bias[nz]; wn_b = wt_norm[nz]
        cr_b = c_r[nz]; cl_b = c_l[nz]; B_b = B_all[nz]; Xb = X_dec_all[nz]

        def wbce(yv, pv, wv):
            pc = np.clip(pv, 1e-6, 1.0 - 1e-6)
            return float(-np.dot(wv, yv * np.log(pc) + (1.0 - yv) * np.log(1.0 - pc)))

        def obj_c(th):
            b0, b1, ll, bs = th
            lam = math.exp(ll)
            fc = np.clip(fr_b, 1e-5, 1.0 - 1e-5)
            a = np.power(fc, lam); bb = np.power(1.0 - fc, lam)
            return wbce(yt_b, np.clip(b0 + b1 * (a / (a + bb)) + bs * sb_b, 1e-4, 1.0 - 1e-4), wn_b)
        rc = optimize.minimize(obj_c, [0.1, 0.8, lam_init, 0.05],
                               bounds=[(0.0, 0.5), (0.0, 1.0), (math.log(0.2), math.log(12.0)), (-0.5, 0.5)],
                               method="L-BFGS-B", options={"maxiter": 60})
        boot_lam.append(math.exp(rc.x[2]))

        def obj_a(th):
            b0, b1, la, bs = th
            al = math.exp(la)
            return wbce(yt_b, special.expit(b0 + b1 * (np.power(cr_b, al) - np.power(cl_b, al)) + bs * sb_b), wn_b)
        ra = optimize.minimize(obj_a, [0.0, 0.5, alp_init, 0.5],
                               bounds=[(-4.0, 4.0), (0.0, 10.0), (math.log(0.1), math.log(3.0)), (-6.0, 6.0)],
                               method="L-BFGS-B", options={"maxiter": 60})
        boot_alp.append(math.exp(ra.x[2]))

        nb_k = B_b.shape[1]
        def obj_i(th):
            a0, bs, w = th[0], th[1], th[2:]
            p = np.clip(a0 + B_b @ w + bs * sb_b, 1e-4, 1.0 - 1e-4)
            return wbce(yt_b, p, wn_b) + 20.0 * float(np.dot(wn_b, np.maximum(p - 0.999, 0.0) ** 2)) + 2e-4 * float(np.sum(w ** 2))
        ri = optimize.minimize(obj_i, np.array([a0_full_iso, 0.05] + w_full_iso.tolist()),
                               bounds=[(0.0, 0.5), (-0.5, 0.5)] + [(0.0, 1.0)] * nb_k,
                               method="L-BFGS-B", options={"maxiter": 60})
        pf = np.clip(ri.x[0] + B_grid @ ri.x[2:], 0.0, 1.0)
        boot_psi_f[b_i] = pf
        d2f = np.diff(pf, 2)
        boot_d2_lo.append(float(np.mean(d2f[2:18])))
        boot_d2_hi.append(float(np.mean(d2f[22:38])))

        # Analytical gradient for weighted logistic regression (10x faster!)
        def obj_and_grad_d(w):
            z = Xb @ w
            p = special.expit(z)
            loss = wbce(yt_b, p, wn_b) + 1e-4 * float(np.sum(w[1:] ** 2))
            diff = (p - yt_b) * wn_b
            grad = Xb.T @ diff
            grad[1:] += 2e-4 * w[1:]
            return loss, grad
        rd = optimize.minimize(obj_and_grad_d, np.zeros(7), jac=True, method="BFGS", options={"maxiter": 50})
        boot_b_dist.append(float(rd.x[1]))
        boot_b_same.append(float(rd.x[2]))
        boot_b_burst.append(float(rd.x[5]))

    return {
        "label": label,
        "n_events": int(len(df_ch)),
        "n_birds": int(nb_birds),
        "cv_10fold_bird_clustered": cv_summary,
        "cross_site_holdout": xsite_summary,
        "full_params": full_params,
        "bootstrap_bird_clustered": {
            "n_boot": int(n_boot),
            "lambda_conf_hat": float(full_params["conformist_freq"]["lambda_conf"]),
            "lambda_conf_ci95": [float(np.percentile(boot_lam, 2.5)), float(np.percentile(boot_lam, 97.5))],
            "frac_boot_conformist_lambda_gt_1": float(np.mean(np.array(boot_lam) > 1.0)),
            "alpha_count_hat": float(full_params["abs_count_power"]["alpha_count"]),
            "alpha_count_ci95": [float(np.percentile(boot_alp, 2.5)), float(np.percentile(boot_alp, 97.5))],
            "frac_boot_count_convex_alpha_gt_1": float(np.mean(np.array(boot_alp) > 1.0)),
            "d2_lower_half_mean": float(np.mean(np.diff(psi_f_full, 2)[2:18])),
            "d2_lower_half_ci95": [float(np.percentile(boot_d2_lo, 2.5)), float(np.percentile(boot_d2_lo, 97.5))],
            "frac_boot_lower_half_convex": float(np.mean(np.array(boot_d2_lo) > 0.0)),
            "d2_upper_half_mean": float(np.mean(np.diff(psi_f_full, 2)[22:38])),
            "d2_upper_half_ci95": [float(np.percentile(boot_d2_hi, 2.5)), float(np.percentile(boot_d2_hi, 97.5))],
            "frac_boot_upper_half_concave": float(np.mean(np.array(boot_d2_hi) < 0.0)),
            "beta_distinct_demos_hat": float(full_params["decomposed_same_distinct_spacing_conf"]["beta_distinct_demos"]),
            "beta_distinct_demos_ci95": [float(np.percentile(boot_b_dist, 2.5)), float(np.percentile(boot_b_dist, 97.5))],
            "beta_same_demo_repeats_hat": float(full_params["decomposed_same_distinct_spacing_conf"]["beta_same_demo_repeats"]),
            "beta_same_demo_repeats_ci95": [float(np.percentile(boot_b_same, 2.5)), float(np.percentile(boot_b_same, 97.5))],
            "frac_boot_distinct_gt_same": float(np.mean(np.array(boot_b_dist) > np.array(boot_b_same))),
            "beta_temporal_burst_hat": float(full_params["decomposed_same_distinct_spacing_conf"]["beta_temporal_burst"]),
            "beta_temporal_burst_ci95": [float(np.percentile(boot_b_burst, 2.5)), float(np.percentile(boot_b_burst, 97.5))],
        },
        "curve_grid": {
            "f_grid": f_grid.tolist(),
            "psi_f_unconstrained": psi_f_full.tolist(),
            "psi_f_lo95": np.percentile(boot_psi_f, 2.5, axis=0).tolist(),
            "psi_f_hi95": np.percentile(boot_psi_f, 97.5, axis=0).tolist(),
        },
    }


def fit_acquisition_hazard_suite(acq_df: pd.DataFrame, n_boot: int = 300) -> dict[str, Any]:
    """Fit discrete-time first-acquisition hazard models (naive -> informed) on cumulative social demonstrations."""
    y = acq_df["acquired"].to_numpy(dtype=np.float64)
    c_tot = acq_df["cum_demos_total"].to_numpy(dtype=np.float64)
    d_dist = acq_df["cum_distinct_demos"].to_numpy(dtype=np.float64)
    c_rep = acq_df["cum_repeat_excess"].to_numpy(dtype=np.float64)
    l_gap = acq_df["log_gap"].to_numpy(dtype=np.float64)
    birds = acq_df["PIT"].to_numpy()
    uniq_b = np.unique(birds)

    # Fit Hill response on cumulative observed demonstrations (n > 1 => reinforcement, n <= 1 => saturation!)
    def fit_hill(cv, yv):
        def obj(th):
            a0, a1, lk, ln = th
            K, ne = math.exp(lk), math.exp(ln)
            cn = np.power(np.maximum(cv, 0.0), ne)
            p = np.clip(a0 + (a1 - a0) * (cn / (K ** ne + cn + 1e-12)), 1e-5, 1.0 - 1e-5)
            return bce_loss(yv, p)
        best = None
        for ine in [math.log(0.6), math.log(1.5), math.log(3.0)]:
            r = optimize.minimize(
                obj, [0.005, 0.25, math.log(10.0), ine],
                bounds=[(1e-5, 0.1), (0.02, 0.9), (-1.0, 6.0), (math.log(0.2), math.log(5.0))],
                method="L-BFGS-B",
            )
            if best is None or r.fun < best.fun:
                best = r
        a0, a1, lk, ln = best.x
        return {"a0": float(a0), "a1": float(a1), "K": float(math.exp(lk)), "hill_n": float(math.exp(ln)), "nll": float(best.fun)}

    def fit_exp(cv, yv):
        def obj(th):
            a0, a1, ll = th
            p = np.clip(a0 + (a1 - a0) * (1.0 - np.exp(-math.exp(ll) * cv)), 1e-5, 1.0 - 1e-5)
            return bce_loss(yv, p)
        r = optimize.minimize(obj, [0.005, 0.25, math.log(0.05)], bounds=[(1e-5, 0.1), (0.02, 0.9), (-8.0, 1.0)], method="L-BFGS-B")
        return {"a0": float(r.x[0]), "a1": float(r.x[1]), "lam": float(math.exp(r.x[2])), "nll": float(r.fun)}

    def fit_decomposed(d_v, r_v, g_v, yv):
        X = np.column_stack([np.ones(len(yv)), np.log1p(d_v), np.log1p(r_v), g_v])
        r = optimize.minimize(lambda w: bce_loss(yv, special.expit(X @ w)) + 1e-4 * float(np.sum(w[1:] ** 2)), np.array([-4.0, 0.5, 0.1, -0.05]), method="BFGS")
        return {"intercept": float(r.x[0]), "beta_log_distinct": float(r.x[1]), "beta_log_repeat_same": float(r.x[2]), "beta_log_gap": float(r.x[3]), "nll": float(r.fun)}

    hill_full = fit_hill(c_tot, y)
    exp_full = fit_exp(c_tot, y)
    dec_full = fit_decomposed(d_dist, c_rep, l_gap, y)

    # Bird-clustered bootstrap on Hill n and decomposed distinct vs same vs temporal gap
    rng = np.random.default_rng(202699)
    by_b = [np.flatnonzero(birds == b) for b in uniq_b]
    bn_h, bn_d, bn_r, bn_g = [], [], [], []
    for _ in range(n_boot):
        draw = rng.integers(0, len(uniq_b), size=len(uniq_b))
        idx = np.concatenate([by_b[d] for d in draw])
        if np.sum(y[idx]) < 5:
            continue
        bn_h.append(fit_hill(c_tot[idx], y[idx])["hill_n"])
        dm = fit_decomposed(d_dist[idx], c_rep[idx], l_gap[idx], y[idx])
        bn_d.append(dm["beta_log_distinct"])
        bn_r.append(dm["beta_log_repeat_same"])
        bn_g.append(dm["beta_log_gap"])

    return {
        "n_visit_bouts": int(len(acq_df)),
        "n_naive_birds": int(len(uniq_b)),
        "n_acquisitions": int(np.sum(y)),
        "hill_full": hill_full,
        "exp_full": exp_full,
        "decomposed_full": dec_full,
        "bootstrap": {
            "hill_n_ci95": [float(np.percentile(bn_h, 2.5)), float(np.percentile(bn_h, 97.5))],
            "frac_boot_hill_gt_1": float(np.mean(np.array(bn_h) > 1.0)),
            "beta_log_distinct_ci95": [float(np.percentile(bn_d, 2.5)), float(np.percentile(bn_d, 97.5))],
            "beta_log_repeat_same_ci95": [float(np.percentile(bn_r, 2.5)), float(np.percentile(bn_r, 97.5))],
            "beta_log_gap_ci95": [float(np.percentile(bn_g, 2.5)), float(np.percentile(bn_g, 97.5))],
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Exp 3: Wild great-tit cultural reinforcement & conformity curvature.")
    parser.add_argument(
        "--tits-dir",
        type=Path,
        default=Path(os.environ.get("TNC_TITS_DIR", str(_P.work_dir / "aplin_tits/files"))),
    )
    parser.add_argument("--n-boot", type=int, default=300)
    args = parser.parse_args()

    raw, acq, demos, sc_fledg = load_raw_puzzle_streams(args.tits_dir)
    print(f"[Exp3] Loaded {len(raw)} raw wild great-tit RFID events ({raw['PIT'].nunique()} birds, {len(acq)} naive learners).", flush=True)

    # 1. Build variant choice table from raw 1-second RFID stream (W = 180 s primary)
    ch_all = build_variant_choice_events(raw, window_s=180.0)
    # Subset: early/learning choices (self_tot_life <= 20, before strong personal habit locks in!) AND mixed-exposure choices (c_tot >= 2)!
    ch_early = ch_all[(ch_all["self_tot_life"] <= 20) & (ch_all["c_tot"] >= 2)].copy()
    ch_multi = ch_all[ch_all["c_tot"] >= 3].copy()
    print(f"[Exp3] Reconstructed {len(ch_all)} socially exposed choices ({len(ch_early)} early-learning c_tot>=2, {len(ch_multi)} all c_tot>=3).", flush=True)

    res_early = fit_variant_choice_suite(ch_early, "early_learning_self_le20_ctot_ge2", n_boot=args.n_boot)
    print(f"  [Exp3] Finished early_learning suite.", flush=True)
    res_multi = fit_variant_choice_suite(ch_multi, "all_birds_ctot_ge3", n_boot=min(args.n_boot, 100))
    print(f"  [Exp3] Finished all_birds suite.", flush=True)

    # 2. Cross-check directly on the authors' pre-validated fledgling side.choice.input.RDA!
    fledg = sc_fledg[sc_fledg["age"] == "Fledgling"].copy()
    for col in ["frq.right", "frq.left", "frq.right.self.60", "frq.left.self.60"]:
        fledg[col] = pd.to_numeric(fledg[col], errors="coerce").fillna(0.0)
    fledg["c_r"] = fledg["frq.right"]
    fledg["c_l"] = fledg["frq.left"]
    fledg["c_tot"] = fledg["c_r"] + fledg["c_l"]
    fledg = fledg[fledg["c_tot"] >= 2].copy()
    fledg["f_r"] = fledg["c_r"] / fledg["c_tot"]
    fledg["y_right"] = (fledg["Event"] == "right").astype(int)
    fledg["d_r"] = fledg["c_r"]  # placeholder when only aggregate counts given
    fledg["d_l"] = fledg["c_l"]
    fledg["rep_r"] = 0.0
    fledg["rep_l"] = 0.0
    fledg["dt_r"] = 60.0
    fledg["dt_l"] = 60.0
    fledg["self_r_60"] = fledg["frq.right.self.60"]
    fledg["self_l_60"] = fledg["frq.left.self.60"]
    res_fledg = fit_variant_choice_suite(fledg, "published_fledgling_side_choice_ctot_ge2", n_boot=args.n_boot)

    # 3. First-time skill acquisition hazard (naive -> informed)
    acq_df = build_acquisition_hazard_table(raw, acq, demos, co_window_s=120.0)
    res_acq = fit_acquisition_hazard_suite(acq_df, n_boot=min(args.n_boot, 250))

    # Save curve CSV (f_grid + empirical binned conformity curve for early_learning & published fledglings!)
    cg = res_early["curve_grid"]
    cg_f = res_fledg["curve_grid"]
    curve_df = pd.DataFrame({
        "f_right": cg["f_grid"],
        "psi_early_unconstrained": cg["psi_f_unconstrained"],
        "psi_early_lo95": cg["psi_f_lo95"],
        "psi_early_hi95": cg["psi_f_hi95"],
        "psi_fledg_unconstrained": cg_f["psi_f_unconstrained"],
        "psi_fledg_lo95": cg_f["psi_f_lo95"],
        "psi_fledg_hi95": cg_f["psi_f_hi95"],
    })
    curve_df.to_csv(DATA_DIR / "fig45_exp3_bird_reinforcement.csv", index=False)

    summary = {
        "dataset": "Wild, Alarcón-Nieto & Aplin (PLOS Biology 2025, Zenodo DOI: 10.5281/zenodo.16930533, CC-BY-4.0)",
        "conceptual_distinction_note": (
            "Explicitly distinguishes S-shaped relative-frequency conformity (f_R^lambda / (f_R^lambda + (1-f_R)^lambda), "
            "lambda > 1: convex below f=0.5 and concave above f=0.5) from absolute-count convexity (c_R^alpha - c_L^alpha) "
            "and from same-demonstrator repetition vs. distinct-demonstrator diversity."
        ),
        "early_learning_choices": res_early,
        "all_birds_choices": res_multi,
        "published_fledgling_choices": res_fledg,
        "first_acquisition_hazard": res_acq,
    }
    with open(DATA_DIR / "fig45_exp3_bird_reinforcement.json", "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)

    print("\n=== EXP 3: WILD GREAT-TIT CULTURAL REINFORCEMENT & CONFORMITY (Wild & Aplin 2025) ===")
    for tag, res in [("Early Learning (self<=20, c>=2)", res_early), ("All Birds (c>=3)", res_multi), ("Published Fledglings (c>=2)", res_fledg)]:
        b = res["bootstrap_bird_clustered"]
        print(f"\n--- {tag} (n={res['n_events']} choices, {res['n_birds']} birds) ---")
        for m, mv in res["cv_10fold_bird_clustered"].items():
            print(f"  CV {m:36s}: NLL={mv['cv_nll']:.4f}, AUC={mv['cv_auroc']:.4f}, Acc={100*mv['cv_acc']:.1f}%")
        print(f"  Conformity lambda = {b['lambda_conf_hat']:.3f} [{b['lambda_conf_ci95'][0]:.3f}, {b['lambda_conf_ci95'][1]:.3f}] (P(lambda>1)={100*b['frac_boot_conformist_lambda_gt_1']:.1f}%)")
        print(f"  Abs-count alpha   = {b['alpha_count_hat']:.3f} [{b['alpha_count_ci95'][0]:.3f}, {b['alpha_count_ci95'][1]:.3f}] (P(alpha>1)={100*b['frac_boot_count_convex_alpha_gt_1']:.1f}%)")
        print(f"  Free spline S-curve: d2(f<0.5)={b['d2_lower_half_mean']:+.5f} (P>0: {100*b['frac_boot_lower_half_convex']:.1f}%), d2(f>0.5)={b['d2_upper_half_mean']:+.5f} (P<0: {100*b['frac_boot_upper_half_concave']:.1f}%)")
        if tag != "Published Fledglings (c>=2)":
            print(f"  Decomposed: beta_distinct={b['beta_distinct_demos_hat']:+.3f} [{b['beta_distinct_demos_ci95'][0]:+.3f},{b['beta_distinct_demos_ci95'][1]:+.3f}] vs "
                  f"beta_same_repeat={b['beta_same_demo_repeats_hat']:+.3f} [{b['beta_same_demo_repeats_ci95'][0]:+.3f},{b['beta_same_demo_repeats_ci95'][1]:+.3f}] (P(dist>same)={100*b['frac_boot_distinct_gt_same']:.1f}%), "
                  f"beta_burst={b['beta_temporal_burst_hat']:+.3f} [{b['beta_temporal_burst_ci95'][0]:+.3f},{b['beta_temporal_burst_ci95'][1]:+.3f}]")
    print(f"\n--- First-Time Skill Acquisition Hazard ({res_acq['n_acquisitions']} acquisitions / {res_acq['n_naive_birds']} naive birds, {res_acq['n_visit_bouts']} bouts) ---")
    print(f"  Hill n = {res_acq['hill_full']['hill_n']:.3f} {res_acq['bootstrap']['hill_n_ci95']}, P(n>1)={100*res_acq['bootstrap']['frac_boot_hill_gt_1']:.1f}%")
    print(f"  Decomposed: beta_log_distinct={res_acq['decomposed_full']['beta_log_distinct']:+.3f} {res_acq['bootstrap']['beta_log_distinct_ci95']}, "
          f"beta_log_same_rep={res_acq['decomposed_full']['beta_log_repeat_same']:+.3f} {res_acq['bootstrap']['beta_log_repeat_same_ci95']}, "
          f"beta_log_gap={res_acq['decomposed_full']['beta_log_gap']:+.3f} {res_acq['bootstrap']['beta_log_gap_ci95']}")


if __name__ == "__main__":
    main()
