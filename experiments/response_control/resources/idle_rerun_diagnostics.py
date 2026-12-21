"""Audit and compare the clean idle-host replication of the locked H14-H15 workstation test."""

from __future__ import annotations

import json
import shutil
from pathlib import Path
import numpy as np
import pandas as pd
from settings import DATA, stream
from traffic import D, N, POLICIES, R
from live import C, SPEED, source_hash
from diagnostics import capacity


def audit_and_compare(idle_src_dir: Path | None = None):
    lock = json.loads((DATA / "live_lock.json").read_text())
    assert source_hash() == lock["hash"], "Locked live/traffic/service hash mismatch!"

    if idle_src_dir is not None and (idle_src_dir / "live_holdout.csv").exists():
        df_new = pd.read_csv(idle_src_dir / "live_holdout.csv")
        df_new["stage"] = "idle"
        df_new.to_csv(DATA / "live_idle.csv", index=False)
        shutil.copyfile(idle_src_dir / "jobs_holdout.parquet", DATA / "jobs_idle.parquet")

    # Verify all per-job invariants on live_idle.csv + jobs_idle.parquet
    df_idle = pd.read_csv(DATA / "live_idle.csv")
    jobs_idle = pd.read_parquet(DATA / "jobs_idle.parquet")
    assert len(df_idle) == lock["blocks"] * len(POLICIES) * len(SPEED)
    assert len(jobs_idle) == len(df_idle) * R * N * C and df_idle.units.eq(144).all()
    assert jobs_idle.groupby(["trial", "receiver", "message"]).size().eq(1).all()
    for trial, a in jobs_idle.groupby("trial"):
        row = df_idle.loc[df_idle.trial == trial].iloc[0]
        assert (a.begin >= a.release - 1e-6).all()
        assert np.allclose((a.end - a.release <= D).mean(), row.delivery)
        assert ((a.end - a.begin) >= a.units * 0.5 / row.speed - 1e-6).all()

    comp_rows = []
    stage_overview = []
    for stage in ["holdout", "repeat", "idle"]:
        f = DATA / f"live_{stage}.csv"
        if not f.exists():
            continue
        x = pd.read_csv(f).assign(met=lambda z: z.delivery >= 0.9)
        whole_qc_blocks = int(x.groupby("block").qc.all().sum())
        passing_trials = int(x.qc.sum())
        p155 = x[x.speed == 155].pivot(index="block", columns="policy", values="delivery")
        diff_gf = (p155["guided"] - p155["feedback"]).to_numpy()
        boot_gf = stream("idle_contrast", stage).choice(diff_gf, (4000, len(diff_gf))).mean(1)

        # Capacity qualification across all 24 blocks
        piv = x.pivot(index="block", columns=["policy", "speed"], values="delivery")
        vals = (
            piv.reindex(columns=pd.MultiIndex.from_product([POLICIES, SPEED]))
            .values.reshape(len(piv), 4, -1)
            .transpose(1, 0, 2)
        )
        good, saving, passed = capacity(vals)
        stage_overview.append(
            dict(
                stage=stage,
                trials_passed_qc=passing_trials,
                total_trials=len(x),
                whole_blocks_passed_qc=whole_qc_blocks,
                total_blocks=int(x.block.nunique()),
                median_send_p95_ms=float(x.send_p95_ms.median()),
                p95_send_p95_ms=float(x.send_p95_ms.quantile(0.95)),
                max_send_p95_ms=float(x.send_p95_ms.max()),
                guided_minus_feedback_155_pp=float(diff_gf.mean() * 100),
                gf_ci_lo_pp=float(np.quantile(boot_gf, 0.025) * 100),
                gf_ci_hi_pp=float(np.quantile(boot_gf, 0.975) * 100),
                rate_pacing=float(good[0]) if np.isfinite(good[0]) else np.nan,
                rate_delay=float(good[1]) if np.isfinite(good[1]) else np.nan,
                rate_feedback=float(good[2]) if np.isfinite(good[2]) else np.nan,
                rate_guided=float(good[3]) if np.isfinite(good[3]) else np.nan,
                saving_pct=float(saving * 100) if np.isfinite(saving) else np.nan,
                joint_passed=bool(passed),
            )
        )
        for (pol, spd), g in x.groupby(["policy", "speed"]):
            comp_rows.append(
                dict(
                    stage=stage,
                    policy=pol,
                    speed=int(spd),
                    blocks=len(g),
                    met=int(g.met.sum()),
                    delivery_pct=float(g.delivery.mean() * 100),
                    p95_ms=float(g.p95_ms.mean()),
                    throughput=float(g.throughput.mean()),
                    cpu_ms=float(g.cpu_s.mean() * 1000),
                    qc_passed=int(g.qc.sum()),
                    mean_send_err_ms=float(g.send_p95_ms.mean()),
                )
            )

    ov_df = pd.DataFrame(stage_overview)
    comp_df = pd.DataFrame(comp_rows)
    ov_df.to_csv(DATA / "live_idle_overview.csv", index=False)
    comp_df.to_csv(DATA / "live_idle_comparison.csv", index=False)
    (DATA / "live_idle_summary.json").write_text(
        json.dumps(
            dict(
                source_hash=lock["hash"],
                overview=stage_overview,
                idle_at_155=comp_df.query("stage=='idle' and speed==155").to_dict(orient="records"),
            ),
            indent=2,
        )
        + "\n"
    )
    print("=== Stage Overview (holdout vs repeat vs clean idle-host rerun) ===")
    print(ov_df.round(3).to_string(index=False))
    print("\n=== Clean Idle-Host Rerun at 155 and 180 units/s ===")
    print(comp_df.query("stage=='idle' and speed in (155, 180)").round(2).to_string(index=False))


if __name__ == "__main__":
    import sys

    src = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else None
    audit_and_compare(src)
