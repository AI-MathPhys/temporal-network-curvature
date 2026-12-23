"""Response-uncertainty vs. schedule-drift decomposition and constructive cures."""

from __future__ import annotations

import json
import numpy as np
import pandas as pd
from settings import DATA, OUT, stream
from candidate_interventions import ACTIONS
from certificates import MENUS, TOL, pairwise, windows_panel


def family_boot_ci(df: pd.DataFrame, col: str, tag: str, n_boot: int = 2000):
    fam_vals = df.groupby("family")[col].mean().to_numpy()
    mean_val = float(fam_vals.mean())
    rng = stream("drift_boot", tag)
    idx = rng.integers(len(fam_vals), size=(n_boot, len(fam_vals)))
    boots = fam_vals[idx].mean(axis=1)
    return mean_val, float(np.quantile(boots, 0.025)), float(np.quantile(boots, 0.975))


def run_decomposition():
    cs = pd.read_parquet(OUT / "candidate_spectra.parquet").query(
        "id >= 3 and id < 354 and d == 10 and budget == 0.20"
    )
    src = pd.read_csv(OUT / "sources.csv").set_index("id")

    # Pre-extract per-network window panels
    panels = {}
    for i, g in cs.groupby("id"):
        K, Y = windows_panel(g)
        if len(Y) < 3:
            continue
        panels[i] = (K, Y, src.loc[i, "family"], src.loc[i, "domain"])

    # Precompute leave-one-family-out cross-family mean training regret for shrinkage prior
    # Use each network's available training windows (all except last) to compute its per-action regret vector
    prior_rows = {}
    for menu, ids in MENUS.items():
        if menu == "strict":
            continue
        fam_vecs = {}
        for i, (K, Y, fam, _) in panels.items():
            Z = Y[:, ids]
            # Training mean regret across all training windows (excluding held-out final window)
            r_tr = pairwise(Z[:-1].mean(0)).max(1)
            fam_vecs.setdefault(fam, []).append(r_tr)
        fam_mean = {f: np.mean(vs, axis=0) for f, vs in fam_vecs.items()}
        all_fams = list(fam_mean.keys())
        prior_rows[menu] = {}
        for f in all_fams:
            others = [fam_mean[o] for o in all_fams if o != f]
            prior_rows[menu][f] = np.mean(others, axis=0)

    records = []
    for i, (K, Y, fam, dom) in panels.items():
        for menu in ["open", "binned"]:
            ids = MENUS[menu]
            Z = Y[:, ids]  # (W, A, K)
            W, A, nK = Z.shape
            test_r = pairwise(Z[-1]).max(1)  # (A,)
            resp_regret = float(test_r.min())
            prior_r = prior_rows[menu][fam]

            # Exact pairwise difference tensor D[w, a, b, k] = Z[w, b, k] - Z[w, a, k]
            D = Z[:, None, :, :] - Z[:, :, None, :]
            # Spot-check orientation on window 0
            assert np.allclose(D[0, 0, -1], Z[0, -1] - Z[0, 0])

            for n in range(1, W):
                D_tr = D[:n]  # (n, A, A, K)
                D_bar = D_tr.mean(axis=0)  # (A, A, K)
                mean_r = np.maximum(0.0, D_bar).max(axis=(1, 2))  # (A,)
                assert np.allclose(mean_r, pairwise(Z[:n].mean(0)).max(1))

                # 1. Naive mean-window empirical selector
                pick_mean = int(mean_r.argmin())
                naive_cert = bool(mean_r[pick_mean] <= TOL + 1e-10)

                # 2. Worst-window minimax selector & certificate
                # max_{w < n} max_{b, k} D[w, a, b, k]
                worst_w_r = np.maximum(0.0, D_tr).max(axis=(0, 2, 3))
                pick_rob = int(worst_w_r.argmin())
                rob_cert = bool(worst_w_r[pick_rob] <= TOL + 1e-10)

                # 3. Empirical-SD drift-buffered certificate (n >= 2)
                if n >= 2:
                    D_sd = D_tr.std(axis=0, ddof=1)
                    eye = np.eye(A, dtype=bool)[:, :, None]
                    buf1_mat = np.where(eye, 0.0, np.maximum(0.0, D_bar + 1.0 * D_sd))
                    buf1_r = buf1_mat.max(axis=(1, 2))
                    pick_buf1 = int(buf1_r.argmin())
                    buf1_cert = bool(buf1_r[pick_buf1] <= TOL + 1e-10)

                    buf2_mat = np.where(eye, 0.0, np.maximum(0.0, D_bar + 2.0 * D_sd))
                    buf2_r = buf2_mat.max(axis=(1, 2))
                    pick_buf2 = int(buf2_r.argmin())
                    buf2_cert = bool(buf2_r[pick_buf2] <= TOL + 1e-10)
                else:
                    pick_buf1, buf1_cert = pick_mean, False
                    pick_buf2, buf2_cert = pick_mean, False

                # 4. Cross-family pooling (lambda=1) & empirical-Bayes shrinkage (lambda=0.5)
                pick_pool = int(prior_r.argmin())
                pick_shrink50 = int((0.5 * mean_r + 0.5 * prior_r).argmin())
                pick_shrink25 = int((0.75 * mean_r + 0.25 * prior_r).argmin())

                # Verify exact non-negative decomposition identity
                tot_mean = float(test_r[pick_mean])
                drift_mean = tot_mean - resp_regret
                assert drift_mean >= -1e-12

                records.append(
                    dict(
                        id=i,
                        family=fam,
                        domain=dom,
                        menu=menu,
                        n=n,
                        available=W - 1,
                        resp_regret=resp_regret,
                        total_mean=tot_mean,
                        drift_mean=max(0.0, drift_mean),
                        total_rob=float(test_r[pick_rob]),
                        drift_rob=max(0.0, float(test_r[pick_rob]) - resp_regret),
                        total_pool=float(test_r[pick_pool]),
                        drift_pool=max(0.0, float(test_r[pick_pool]) - resp_regret),
                        total_shrink50=float(test_r[pick_shrink50]),
                        drift_shrink50=max(0.0, float(test_r[pick_shrink50]) - resp_regret),
                        total_shrink25=float(test_r[pick_shrink25]),
                        drift_shrink25=max(0.0, float(test_r[pick_shrink25]) - resp_regret),
                        naive_cert=naive_cert,
                        naive_fail=naive_cert and (tot_mean > TOL + 1e-10),
                        rob_cert=rob_cert,
                        rob_fail=rob_cert and (float(test_r[pick_rob]) > TOL + 1e-10),
                        buf1_cert=buf1_cert,
                        buf1_fail=buf1_cert and (float(test_r[pick_buf1]) > TOL + 1e-10),
                        buf2_cert=buf2_cert,
                        buf2_fail=buf2_cert and (float(test_r[pick_buf2]) > TOL + 1e-10),
                    )
                )

    df = pd.DataFrame(records)
    df.to_csv(DATA / "drift_decomposition.csv", index=False)

    # Aggregate cure summary across both all-available and fixed 6-window cohorts
    cure_rows = []
    for menu in ["open", "binned"]:
        for cohort, mask in [
            ("all_available", df.menu == menu),
            ("fixed_6win", (df.menu == menu) & (df.available == 5)),
        ]:
            sub = df[mask]
            for n, g in sub.groupby("n"):
                if cohort == "all_available" and n not in [1, 2, 3, 4, 5]:
                    continue
                fam_resp, fam_resp_lo, fam_resp_hi = family_boot_ci(g, "resp_regret", f"{menu}_{cohort}_{n}_resp")
                fam_drift, fam_drift_lo, fam_drift_hi = family_boot_ci(g, "drift_mean", f"{menu}_{cohort}_{n}_drift")
                fam_tot, _, _ = family_boot_ci(g, "total_mean", f"{menu}_{cohort}_{n}_tot")
                fam_pool, _, _ = family_boot_ci(g, "total_pool", f"{menu}_{cohort}_{n}_pool")
                fam_sh50, _, _ = family_boot_ci(g, "total_shrink50", f"{menu}_{cohort}_{n}_sh50")
                cure_rows.append(
                    dict(
                        menu=menu,
                        cohort=cohort,
                        n=int(n),
                        networks=len(g),
                        families=g.family.nunique(),
                        resp_pp=g.resp_regret.mean() * 100,
                        drift_mean_pp=g.drift_mean.mean() * 100,
                        total_mean_pp=g.total_mean.mean() * 100,
                        drift_share_pct=100.0 * g.drift_mean.mean() / max(g.total_mean.mean(), 1e-12),
                        fam_resp_pp=fam_resp * 100,
                        fam_drift_pp=fam_drift * 100,
                        fam_total_pp=fam_tot * 100,
                        fam_drift_share_pct=100.0 * fam_drift / max(fam_tot, 1e-12),
                        total_rob_pp=g.total_rob.mean() * 100,
                        total_shrink25_pp=g.total_shrink25.mean() * 100,
                        total_shrink50_pp=g.total_shrink50.mean() * 100,
                        total_pool_pp=g.total_pool.mean() * 100,
                        fam_pool_pp=fam_pool * 100,
                        fam_shrink50_pp=fam_sh50 * 100,
                        naive_cert=int(g.naive_cert.sum()),
                        naive_fail=int(g.naive_fail.sum()),
                        naive_fr_pct=100.0 * g.naive_fail.sum() / max(int(g.naive_cert.sum()), 1),
                        rob_cert=int(g.rob_cert.sum()),
                        rob_fail=int(g.rob_fail.sum()),
                        rob_fr_pct=100.0 * g.rob_fail.sum() / max(int(g.rob_cert.sum()), 1),
                        buf1_cert=int(g.buf1_cert.sum()),
                        buf1_fail=int(g.buf1_fail.sum()),
                        buf1_fr_pct=100.0 * g.buf1_fail.sum() / max(int(g.buf1_cert.sum()), 1),
                        buf2_cert=int(g.buf2_cert.sum()),
                        buf2_fail=int(g.buf2_fail.sum()),
                        buf2_fr_pct=100.0 * g.buf2_fail.sum() / max(int(g.buf2_cert.sum()), 1),
                    )
                )
    cures = pd.DataFrame(cure_rows)
    cures.to_csv(DATA / "drift_cures_summary.csv", index=False)

    # Matched wide-area GossipSub leave-one-block-out SLA provisioning trade-off (70 uncapped records)
    rep = pd.read_csv(DATA / "matched_replay.csv")
    sla_rows = []
    for method, fn in [
        ("mean", lambda arr: float(np.mean(arr))),
        ("median", lambda arr: float(np.median(arr))),
        ("p75", lambda arr: float(np.quantile(arr, 0.75))),
        ("p90", lambda arr: float(np.quantile(arr, 0.90))),
        ("max", lambda arr: float(np.max(arr))),
    ]:
        hits = 0
        tot = 0
        rel_errs = []
        over_pcts = []
        for sched, g in rep.groupby("schedule"):
            vals = g.s90.to_numpy()
            for idx in range(len(vals)):
                train = np.delete(vals, idx)
                pred = fn(train)
                obs = vals[idx]
                hits += int(pred >= obs - 1e-12)
                tot += 1
                rel_errs.append(abs(pred - obs) / obs)
                over_pcts.append((pred - obs) / obs)
        sla_rows.append(
            dict(
                rule=method,
                blocks_met=hits,
                total_blocks=tot,
                sla_pct=100.0 * hits / tot,
                mare_pct=100.0 * float(np.mean(rel_errs)),
                mean_margin_pct=100.0 * float(np.mean(over_pcts)),
            )
        )
    sla_df = pd.DataFrame(sla_rows)
    sla_df.to_csv(DATA / "drift_sla_provisioning.csv", index=False)

    # Compact headline summary
    summary = dict(
        open_all_n1=cures.query("menu=='open' and cohort=='all_available' and n==1").iloc[0].to_dict(),
        open_fix_n1=cures.query("menu=='open' and cohort=='fixed_6win' and n==1").iloc[0].to_dict(),
        open_fix_n5=cures.query("menu=='open' and cohort=='fixed_6win' and n==5").iloc[0].to_dict(),
        binned_fix_n1=cures.query("menu=='binned' and cohort=='fixed_6win' and n==1").iloc[0].to_dict(),
        binned_fix_n5=cures.query("menu=='binned' and cohort=='fixed_6win' and n==5").iloc[0].to_dict(),
        gossipsub_sla=sla_rows,
    )
    (DATA / "drift_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    return cures, sla_df, summary


if __name__ == "__main__":
    cures, sla, _ = run_decomposition()
    print("=== Fixed 6-window cohort (open & binned) ===")
    cols = [
        "menu", "n", "resp_pp", "drift_mean_pp", "drift_share_pct",
        "total_mean_pp", "total_shrink50_pp", "total_pool_pp",
        "naive_cert", "naive_fr_pct", "rob_cert", "rob_fr_pct", "buf1_cert", "buf1_fr_pct",
    ]
    print(cures[cures.cohort == "fixed_6win"][cols].round(2).to_string(index=False))
    print("\n=== All 238 networks at n=1 (open) ===")
    print(cures[(cures.cohort == "all_available") & (cures.n == 1) & (cures.menu == "open")][cols].round(2).to_string(index=False))
    print("\n=== GossipSub leave-one-block-out SLA provisioning ===")
    print(sla.round(2).to_string(index=False))
