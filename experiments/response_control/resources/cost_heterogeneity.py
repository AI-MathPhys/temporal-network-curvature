"""Cost x heterogeneity and saturation-ceiling decision phase diagram across the Atlas."""

from __future__ import annotations

import json
import numpy as np
import pandas as pd
from settings import DATA, OUT
from candidate_interventions import ACTIONS
from certificates import MENUS, TOL, pairwise

COST_GRID = [
    0.0,
    0.001,
    0.002,
    0.003,
    0.004,
    0.005,
    0.0075,
    0.01,
    0.015,
    0.02,
    0.03,
    0.04,
    0.05,
    0.075,
    0.10,
    0.125,
    0.15,
    0.175,
    0.20,
    0.25,
]


def classify_status_quo(cross: np.ndarray, edited: np.ndarray, cost: float, tol: float = TOL):
    """Classify a menu relative to status quo (action 0 = native, cost 0).

    Returns (regime, r_native, r_min, best_rule) where regime is one of:
      - 'keep_native': status quo is within tol of every alternative for all concave Psi
      - 'act_fixed':   status quo fails tol, but a fixed edited rule is within tol for all concave Psi
      - 'measure':     no deterministic rule is within tol; response identification is required
    """
    fee = cost * edited.astype(float)
    loss = cross + fee[:, None] - fee[None, :]
    worst = loss.max(axis=1)
    r_native = float(worst[0])
    r_min = float(worst.min())
    best_rule = int(worst.argmin())
    if r_native <= tol + 1e-10:
        regime = "keep_native"
    elif r_min <= tol + 1e-10:
        regime = "act_fixed"
    else:
        regime = "measure"
    return regime, r_native, r_min, best_rule


def compute_cost_phase() -> tuple[pd.DataFrame, pd.DataFrame, dict]:
    env = pd.read_parquet(OUT / "envelopes.parquet").query("id < 354 and d == 10")
    q = pd.read_csv(OUT / "intervention_constraints.csv").query("id < 354 and d == 10")
    src = pd.read_csv(OUT / "sources.csv")[["id", "family", "domain"]]
    moved = (
        q.pivot(index=["id", "d", "budget"], columns="action", values="changed_slots")[ACTIONS]
        > 0
    )

    rows = []
    linear_vertex_violations = 0
    for r in env.itertuples():
        k = r.ranks
        Y = 1.0 - np.stack(r.loss)
        ed = moved.loc[r.id, r.d, r.budget].to_numpy()
        # Focus primary sweep on budget == 0.20 across all menus & ceilings, plus budget sensitivity at ceiling == 0
        ceilings = [0, 4, 2] if np.isclose(r.budget, 0.20) else [0]
        for ceiling in ceilings:
            panel = (
                Y
                if ceiling == 0
                else np.stack([np.interp(np.arange(1, ceiling + 1), k, y) for y in Y])
            )
            pair = pairwise(panel)
            for menu, ids in MENUS.items():
                sub = pair[np.ix_(ids, ids)]
                es = ed[ids]
                for cost in COST_GRID:
                    regime, r_nat, r_min, rule = classify_status_quo(sub, es, cost, TOL)
                    # Exact linear-vertex corollary check: when ceiling==0 and cost > TOL, act_fixed must be impossible
                    if ceiling == 0 and cost > TOL + 1e-9 and regime == "act_fixed":
                        linear_vertex_violations += 1
                    rows.append(
                        dict(
                            id=r.id,
                            budget=r.budget,
                            ceiling=ceiling,
                            menu=menu,
                            cost=cost,
                            regime=regime,
                            r_native=r_nat,
                            r_min=r_min,
                            rule=rule,
                        )
                    )

    assert linear_vertex_violations == 0, f"Linear-vertex corollary violated {linear_vertex_violations} times!"

    df = pd.DataFrame(rows).merge(src, on="id", how="left")
    df["keep_native"] = (df.regime == "keep_native").astype(float)
    df["act_fixed"] = (df.regime == "act_fixed").astype(float)
    df["measure"] = (df.regime == "measure").astype(float)

    grp = ["budget", "ceiling", "menu", "cost"]
    fam_means = (
        df.groupby(grp + ["family"])[["keep_native", "act_fixed", "measure", "r_min", "r_native"]]
        .mean()
        .groupby(grp)
        .mean()
        .add_prefix("fam_")
    )
    net_agg = df.groupby(grp).agg(
        n=("id", "size"),
        families=("family", "nunique"),
        keep_native=("keep_native", "sum"),
        act_fixed=("act_fixed", "sum"),
        measure=("measure", "sum"),
        mean_r_min=("r_min", "mean"),
        p95_r_min=("r_min", lambda s: float(np.quantile(s, 0.95))),
        max_r_min=("r_min", "max"),
    )
    phase_summary = net_agg.join(fam_means).reset_index()

    # Exact continuous-cost reconstruction for shared vs source heterogeneity on 2-action swap menus
    # (strict & binned) from heterogeneity.csv, verified against deposited cost in {0.005, 0.02}.
    het = pd.read_csv(DATA / "heterogeneity.csv").merge(src, on="id", how="left")
    het_rows = []
    for scope in ["shared", "source"]:
        for menu in ["binned", "strict"]:
            base = het[(het.scope == scope) & (het.menu == menu) & (het.cost == 0.0)].set_index("id")
            chk005 = het[(het.scope == scope) & (het.menu == menu) & (het.cost == 0.005)].set_index("id")
            chk020 = het[(het.scope == scope) & (het.menu == menu) & (het.cost == 0.02)].set_index("id")
            for idx, r0 in base.iterrows():
                c01 = float(r0.ordinary)  # cross[0, 1]
                # If rule==1 at c=0, then cross[1,0] == pure < cross[0,1].
                # If rule==0 at c=0, then cross[1,0] >= cross[0,1], so native wins for all c >= 0.
                c10 = float(r0.pure) if int(r0.rule) == 1 else c01 + 1.0
                # Exact check against deposited 0.005 and 0.02 rows
                for c_chk, ref_df in [(0.005, chk005), (0.02, chk020)]:
                    w0_chk = max(0.0, c01 - c_chk) if c01 > 0 else 0.0
                    w1_chk = max(0.0, c10 + c_chk) if int(r0.rule) == 1 else w0_chk + 1.0
                    # When no edit occurred (c01 == 0 and rule == 0), both costs are 0
                    if c01 == 0.0 and int(r0.rule) == 0:
                        w0_chk = 0.0
                        p_chk = 0.0
                    else:
                        p_chk = min(w0_chk, w1_chk)
                    assert abs(w0_chk - float(ref_df.loc[idx, "ordinary"])) < 1e-9
                    assert abs(p_chk - float(ref_df.loc[idx, "pure"])) < 1e-9
                for cost in COST_GRID:
                    if c01 == 0.0 and int(r0.rule) == 0:
                        w0, vmin = 0.0, 0.0
                    else:
                        w0 = max(0.0, c01 - cost)
                        w1 = (c10 + cost) if int(r0.rule) == 1 else (w0 + 1.0)
                        vmin = min(w0, w1)
                    if w0 <= TOL + 1e-10:
                        reg = "keep_native"
                    elif vmin <= TOL + 1e-10:
                        reg = "act_fixed"
                    else:
                        reg = "measure"
                    het_rows.append(
                        dict(
                            id=idx,
                            family=r0.family,
                            scope=scope,
                            menu=menu,
                            cost=cost,
                            regime=reg,
                            r_native=w0,
                            r_min=vmin,
                        )
                    )
        # Also include exact deposited open-menu shared vs source at cost in {0, 0.005, 0.02}
        for cost in [0.0, 0.005, 0.02]:
            sub = het[(het.scope == scope) & (het.menu == "open") & (het.cost == cost)]
            for r0 in sub.itertuples():
                # Note: in heterogeneity.csv for open, 'ordinary' is diverse (action 3), 'stage' is relative to diverse.
                # 'pure <= TOL' uniquely determines whether ANY fixed rule suffices (vs 'measure').
                reg = "measure" if r0.stage == "identify" else ("keep_conv" if r0.stage == "sufficient" else "switch_fixed")
                het_rows.append(
                    dict(
                        id=r0.id,
                        family=r0.family,
                        scope=scope,
                        menu="open",
                        cost=cost,
                        regime=reg,
                        r_native=np.nan,
                        r_min=float(r0.pure),
                    )
                )

    hdf = pd.DataFrame(het_rows)
    hdf["is_measure"] = (hdf.regime == "measure").astype(float)
    hdf["is_keep_native"] = (hdf.regime == "keep_native").astype(float)
    hdf["is_act_fixed"] = (hdf.regime == "act_fixed").astype(float)
    hgrp = ["scope", "menu", "cost"]
    hfam = (
        hdf.groupby(hgrp + ["family"])[["is_measure", "is_keep_native", "is_act_fixed", "r_min"]]
        .mean()
        .groupby(hgrp)
        .mean()
        .add_prefix("fam_")
    )
    het_summary = (
        hdf.groupby(hgrp)
        .agg(
            n=("id", "size"),
            measure=("is_measure", "sum"),
            keep_native=("is_keep_native", "sum"),
            act_fixed=("is_act_fixed", "sum"),
            mean_r_min=("r_min", "mean"),
        )
        .join(hfam)
        .reset_index()
    )

    phase_summary.to_csv(DATA / "cost_phase_diagram.csv", index=False)
    het_summary.to_csv(DATA / "cost_heterogeneity_curves.csv", index=False)

    # Extract headline numbers for JSON summary
    p20 = phase_summary.query("budget == 0.20 and menu == 'open'")
    def grab(ceil, c):
        row = p20[(p20.ceiling == ceil) & (np.isclose(p20.cost, c))].iloc[0]
        return dict(
            keep_native=int(row.keep_native),
            act_fixed=int(row.act_fixed),
            measure=int(row.measure),
            fam_measure=float(row.fam_measure),
            mean_r_min_pp=float(row.mean_r_min * 100),
            p95_r_min_pp=float(row.p95_r_min * 100),
        )

    summary = dict(
        n_networks=349,
        tolerance=TOL,
        linear_vertex_violations=linear_vertex_violations,
        open_unrestricted_c0=grab(0, 0.0),
        open_unrestricted_c005=grab(0, 0.005),
        open_unrestricted_c010=grab(0, 0.01),
        open_unrestricted_c020=grab(0, 0.02),
        open_unrestricted_c050=grab(0, 0.05),
        open_unrestricted_c200=grab(0, 0.20),
        open_K4_c020=grab(4, 0.02),
        open_K2_c020=grab(2, 0.02),
        binned_shared_c0=int(het_summary.query("scope=='shared' and menu=='binned' and cost==0").measure.iloc[0]),
        binned_source_c0=int(het_summary.query("scope=='source' and menu=='binned' and cost==0").measure.iloc[0]),
        binned_shared_c005=int(het_summary.query("scope=='shared' and menu=='binned' and cost==0.005").measure.iloc[0]),
        binned_source_c005=int(het_summary.query("scope=='source' and menu=='binned' and cost==0.005").measure.iloc[0]),
        binned_shared_c020=int(het_summary.query("scope=='shared' and menu=='binned' and cost==0.02").measure.iloc[0]),
        binned_source_c020=int(het_summary.query("scope=='source' and menu=='binned' and cost==0.02").measure.iloc[0]),
        open_shared_c0=int(het_summary.query("scope=='shared' and menu=='open' and cost==0").measure.iloc[0]),
        open_source_c0=int(het_summary.query("scope=='source' and menu=='open' and cost==0").measure.iloc[0]),
    )
    (DATA / "cost_phase_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    return phase_summary, het_summary, summary


if __name__ == "__main__":
    _, _, s = compute_cost_phase()
    print(json.dumps(s, indent=2))
