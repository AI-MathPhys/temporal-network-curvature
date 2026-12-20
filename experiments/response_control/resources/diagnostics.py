"""Locked direct comparisons and supplementary diagnostics, no telemetry filters by outcome."""

import json
import numpy as np
import pandas as pd
from settings import DATA, OUT, stream
from traffic import design, fixed, critical, T, N, D, R, POLICIES
from live import C, SPEED, source_hash
from service import required


def capacity(table):
    # Input shape (..., policy, block, speed), return NaN if unaffordable.
    valid = (table >= 0.9).mean(-2) >= 0.9
    good = np.min(np.where(valid, SPEED, np.inf), axis=-1)
    means = table.mean(-2)
    selected = np.sum(means * (np.asarray(SPEED) == good[..., None]), axis=-1)
    a = good[..., :3].min(-1)
    comparison = np.max(
        np.where(good[..., :3] == a[..., None], selected[..., :3], -np.inf), axis=-1
    )
    both = np.isfinite(a) & np.isfinite(good[..., 3])
    saved = 1 - good[..., 3] / np.where(both, a, 1)
    return (
        good,
        np.where(both, saved, np.nan),
        both & (saved >= 0.2 - 1e-12) & (selected[..., 3] >= comparison - 0.01),
    )


def live_summary():
    summaries = []
    res = []
    forecast = []
    samples = []
    lock = json.loads((DATA / "live_lock.json").read_text())
    assert source_hash() == lock["hash"]
    for stage in ["pilot", "holdout", "repeat"]:
        f = DATA / ("live_" + stage + ".csv")
        if not f.exists():
            continue
        x = pd.read_csv(f)
        jobs = pd.read_parquet(DATA / ("jobs_" + stage + ".parquet"))
        assert len(x) == (4 if stage == "pilot" else lock["blocks"]) * len(
            POLICIES
        ) * len(SPEED)
        assert len(jobs) == len(x) * R * N * C and x.units.eq(144).all()
        assert jobs.groupby(["trial", "receiver", "message"]).size().eq(1).all()
        x = x.assign(met=x.delivery >= 0.9)
        for trial, a in jobs.groupby("trial"):
            row = x.loc[x.trial == trial].iloc[0]
            assert (a.begin >= a.release - 1e-6).all()
            assert np.allclose((a.end - a.release <= D).mean(), row.delivery)
            assert ((a.end - a.begin) >= a.units * 0.5 / row.speed - 1e-6).all()
        for scope, g in [
            ("all", x),
            (
                "complete_qc",
                x[x.block.isin(x.groupby("block").qc.all().loc[lambda z: z].index)],
            ),
        ]:
            if not len(g):
                continue
            a = g.pivot(index="block", columns=["policy", "speed"], values="delivery")
            vals = (
                a.reindex(columns=pd.MultiIndex.from_product([POLICIES, SPEED]))
                .values.reshape(len(a), 4, -1)
                .transpose(1, 0, 2)
            )
            assert np.isfinite(vals).all()
            good, saving, success = capacity(vals)
            idx = stream("matched", scope).integers(len(a), size=(4000, len(a)))
            _, boot, hit = capacity(vals.transpose(1, 0, 2)[idx].transpose(0, 2, 1, 3))
            valid = boot[np.isfinite(boot)]
            quant = (
                np.quantile(valid, [0.025, 0.975]) if len(valid) else (np.nan, np.nan)
            )
            res.append(
                dict(
                    stage=stage,
                    scope=scope,
                    blocks=len(a),
                    saving=saving,
                    passed=success,
                    valid_resamples=len(valid),
                    lower=quant[0],
                    upper=quant[1],
                    fraction_joint_success=hit.mean(),
                    **dict(zip(POLICIES, good)),
                )
            )
            for (policy, v), h in g.groupby(["policy", "speed"]):
                key = dict(
                    stage=stage, scope=scope, policy=policy, speed=v, blocks=len(h)
                )
                summaries.append(
                    dict(
                        key,
                        met=int(h.met.sum()),
                        delivery=h.delivery.mean(),
                        throughput=h.throughput.mean(),
                        p95_ms=h.p95_ms.mean(),
                        cpu_ms=h.cpu_s.mean() * 1000,
                        qc=int(h.qc.sum()),
                        send_error=h.send_p95_ms.mean(),
                        monotone=bool(
                            all(
                                g[(g.policy == policy) & (g.speed >= v)]
                                .groupby("speed")
                                .met.mean()
                                >= 0.9
                            )
                        ),
                    )
                )
        # Assessed on the first sufficient *nominal* rate on the predeclared grid.
        for block, sub in x.groupby("block"):
            nom, delays, work = design(
                "pilot" if stage == "pilot" else "holdout", block, C
            )
            plans = fixed(nom, work, C)
            for policy, z in sub.groupby("policy"):
                z = z.sort_values("speed")
                observed = z.loc[z.met, "speed"].min()
                if policy == "feedback":
                    continue
                scheduled = (
                    plans[policy][None, :, None] + np.arange(C)[:, None, None] * T
                )
                rates = critical(scheduled + nom, work)
                forecasted = required(rates, [0.90])[0]
                assert np.allclose(forecasted, z.predicted.iloc[0])
                available = z[z.speed >= forecasted]
                first = available.iloc[0] if len(available) else None
                actual = critical(scheduled + delays, work)
                forecast.append(
                    dict(
                        stage=stage,
                        block=block,
                        policy=policy,
                        nominal=forecasted,
                        observed=observed,
                        grid=first.speed if first is not None else np.nan,
                        attained=first.delivery if first is not None else np.nan,
                        absolute=abs((rates <= first.speed).mean() - first.delivery)
                        if first is not None
                        else np.nan,
                        realized_path=required(actual, [0.90])[0],
                    )
                )
            # Matched delivery difference, held at the first primary conventional qualifying rate.
            for v, y in sub.groupby("speed"):
                p = y.set_index("policy").delivery
                samples.append(
                    dict(stage=stage, block=block, speed=v, delta=p.guided - p.feedback)
                )
    pd.DataFrame(summaries).to_csv(DATA / "live_summary.csv", index=False)
    pd.DataFrame(res).to_csv(DATA / "resource_test.csv", index=False)
    pd.DataFrame(forecast).to_csv(DATA / "before_deployment.csv", index=False)
    vals = []
    for (stage, v), h in pd.DataFrame(samples).groupby(["stage", "speed"]):
        boot = (
            stream("contrast", stage).choice(h.delta.to_numpy(), (4000, len(h))).mean(1)
        )
        vals.append(
            dict(
                stage=stage,
                speed=v,
                mean=h.delta.mean(),
                lower=np.quantile(boot, 0.025),
                upper=np.quantile(boot, 0.975),
            )
        )
    pd.DataFrame(vals).to_csv(DATA / "feedback_contrast.csv", index=False)


def archived():
    x = pd.read_csv(DATA / "matched_replay.csv")
    rows = []
    for k, a in x.groupby("schedule"):
        for target in ["s80", "s90", "s95", "s99"]:
            diff = (
                a.set_index("block")[target]
                - x[x.schedule == "curvature_guided"].set_index("block")[target]
            )
            boot = stream("trace").choice(diff, (4000, len(diff))).mean(1)
            rows.append(
                dict(
                    schedule=k,
                    target=target,
                    median=a[target].median(),
                    difference=diff.mean(),
                    lower=np.quantile(boot, 0.025),
                    upper=np.quantile(boot, 0.975),
                )
            )
    pd.DataFrame(rows).to_csv(DATA / "trace_comparison.csv", index=False)
    count = (
        pd.read_parquet(DATA / "phase_diagram.parquet")
        .query('d==10 and budget==.2 and menu=="open" and cost==0 and ceiling==0')
        .merge(pd.read_csv(OUT / "measurement_screen.csv"))
    )
    assert len(count) == 349
    count["need_bank"] = count.initial > 0.005 + 1e-10
    stats = pd.read_parquet(OUT / "acquisition_paths.parquet")
    active = stats[
        (stats.id.isin(count.loc[count.need_bank, "id"])) & (stats.budget == 16)
    ]
    q = active.groupby("method").first_certificate.mean().reset_index()
    q["conditional_cases"] = count.need_bank.sum()
    q["unconditional_upper"] = q.first_certificate * q.conditional_cases / len(count)
    q.to_csv(DATA / "response_burden.csv", index=False)
    early = pd.read_csv(DATA / "early_windows.csv")
    out = []
    for (menu, n), v in early.groupby(["menu", "n"]):
        # Compare only paired sites for the denominator in the frozen five-window cohort.
        for cohort, z in [("available", v), ("fixed", v[v.available == 5])]:
            out.append(
                dict(
                    menu=menu,
                    n=n,
                    cohort=cohort,
                    cases=len(z),
                    optimistic=int(z.naive.sum()),
                    failed=int(z.false_reassurance.sum()),
                    failure_rate=z.false_reassurance.sum() / max(z.naive.sum(), 1),
                    mean=z.observed.mean(),
                    conventional=z.conventional.mean(),
                )
            )
    pd.DataFrame(out).to_csv(DATA / "temporal_summary.csv", index=False)


if __name__ == "__main__":
    archived()
    live_summary()
