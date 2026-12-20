"""Reanalyse archived, frozen and live evidence without imputing missing arms."""

from capacity_optimization import allocate, pooled
from common_rc import OUT, REPO, dump, json, np, pd, save, stream
from rank_regret import regret
from robust_mixture import solve

WAN = REPO / "experiments/distributed_gossipsub/wan_2026"
TARGETS = [0.8, 0.9, 0.95, 0.99]


def counterfactual(f):
    trial = []
    resources = []
    marg = []
    for run, x in f[f.run.str.contains("_k0")].groupby("run"):
        study = x.study.iloc[0]
        if study == "two_site":
            continue
        name = run.split("_k0")[1].strip("_") or run[-4]
        key = run.split("_k0")[0] if "_k0_" in run else run[:-5]
        M, _ = pooled(x)
        y = M.sum(0).cumsum() / M.sum()
        trial.append(
            dict(
                study=study,
                run=run,
                block=key,
                schedule=name,
                offers=M.sum(),
                k1=y[0],
                k2=y[1],
            )
        )
    t = pd.DataFrame(trial)
    summary = {
        r["metrics"]["run"]: r["metrics"]
        for r in map(
            json.loads, (WAN / "summaries/shared-809.jsonl").read_text().splitlines()
        )
    }
    t["primary"] = ~t.study.isin(["shared_809", "transfer_252"]) | t.run.str.startswith(
        "full_F2"
    )
    t["quality_ok"] = [
        summary[k]["quality_ok"] if k in summary else None for k in t.run
    ]
    save(t, "uncapped_arrivals.csv")
    for (study, name), x in t[t.primary].groupby(["study", "schedule"]):
        part = f[f.run.isin(x.run)]
        M, ids = pooled(part)
        assert all(part.groupby("run").size() == len(ids))
        k = M.sum(0)
        curve = k.cumsum() / M.sum()
        base = dict(
            study=study, schedule=name, runs=len(x), receivers=len(M), mass=M.sum()
        )
        for j, (v, y) in enumerate(zip(k, curve), 1):
            marg.append(dict(base, K=j, increment=v / M.sum(), admission=y))
        for eta in TARGETS:
            K, caps, admitted = allocate(M, eta)
            resources.append(
                dict(
                    base,
                    target=eta,
                    K=K,
                    common_slots=K * len(M),
                    joint_slots=caps.sum(),
                    attained=admitted,
                    assignment="|".join(f"{k}={c}" for k, c in zip(ids, caps)),
                )
            )
    r = save(resources, "capacity_tradeoffs.csv")
    save(marg, "capacity_margins.csv")
    joint = []
    for (study, target), grp in r.groupby(["study", "target"]):
        best = grp.sort_values(["joint_slots", "schedule"]).iloc[0]
        fixed = grp.sort_values(["common_slots", "schedule"]).iloc[0]
        for row in grp.itertuples():
            joint.append(
                dict(
                    study=study,
                    target=target,
                    reference=row.schedule,
                    chosen=best.schedule,
                    common_then_allocate=fixed.joint_slots,
                    independent_schedule=fixed.schedule,
                    joint=best.joint_slots,
                    break_even_schedule_cost=row.joint_slots - best.joint_slots,
                    equal_cap_saving=row.K - fixed.K,
                )
            )
    save(joint, "joint_capacity.csv")
    return t


def field(t):
    pairs = []
    outputs = []
    rng = stream("field")
    for phase, file in [
        ("capacity_48", "results"),
        ("confirm_144", "confirmation/results"),
    ]:
        x = pd.read_csv(WAN / "capacity48" / file / "trials.csv")
        if "fleet" not in x:
            x["fleet"] = "pilot"
        y = x.merge(
            t[["run", "k1", "k2", "offers"]],
            on="run",
            how="left",
            suffixes=("", "_raw"),
        )
        assert (
            y.eligible.all()
            and y.loc[y.arm.str.endswith("0"), "offers"].eq(24800).all()
        )
        for (fleet, block), g in y.groupby(["fleet", "block"]):
            s = g.set_index("arm")
            assert len(s) == 6 and s.loc[["A0", "B0"], "offers_raw"].eq(24800).all()
            for letter in "AB":
                for K in (1, 2):
                    a = s.loc[letter + str(K)]
                    pairs.append(
                        dict(
                            study=phase,
                            fleet=fleet,
                            block=block,
                            strict=g.strict.all(),
                            arm=letter,
                            K=K,
                            static=s.loc[letter + "0", "k" + str(K)],
                            admit=1 - a.rejected / a.offers,
                            deadline=a.pct / 100,
                            low=a.low / 100,
                            high=a.high / 100,
                        )
                    )
        z = pd.DataFrame(pairs)
        z = z[z.study == phase]

        def array(g, endpoint):
            return (
                g.pivot(index=["fleet", "block"], columns=["arm", "K"], values=endpoint)
                .to_numpy()
                .reshape(-1, 2, 2)
            )

        if phase == "capacity_48":
            w = solve(array(z, "static").mean(0))[0]
        for scope, g in [
            ("all", z),
            ("strict", z[z.strict]),
            *list(z.groupby("fleet")),
        ]:
            for endpoint in ["static", "admit", "deadline"]:
                S = array(g, endpoint)
                Y = S.mean(0)
                U = regret(Y)
                block = (
                    g[["fleet", "block"]]
                    .drop_duplicates()
                    .sort_values(["fleet", "block"])
                    .reset_index(drop=True)
                )
                boot = np.column_stack(
                    [
                        rng.choice(h.index, (4000, len(h)))
                        for _, h in block.groupby("fleet")
                    ]
                )
                samples = S[boot].mean(1)
                loss = samples.max(1, keepdims=True) - samples
                for name, v in [
                    ("A", np.array([1, 0])),
                    ("B", np.array([0, 1])),
                    ("equal", np.array([0.5, 0.5])),
                    ("pilot_mix", w),
                ]:
                    base = (v @ U).max()
                    gain = loss.max(2).min(1) - (v @ loss).max(1)
                    lower, upper = np.quantile(gain, [0.025, 0.975])
                    outputs.append(
                        dict(
                            study=phase,
                            scope=scope,
                            endpoint=endpoint,
                            policy=name,
                            blocks=len(S),
                            share_A=v[0],
                            k1=v @ Y[:, 0],
                            k2=v @ Y[:, 1],
                            worst=base,
                            gain_best_pure=U.max(1).min() - base,
                            low=lower,
                            high=upper,
                            adaptive=np.mean(
                                (v @ (S.max(1, keepdims=True) - S)).max(1)
                            ),
                        )
                    )
    save(pairs, "capacity_blocks.csv")
    save(outputs, "mixture_transfer.csv")


def other():
    legacy = pd.read_csv(REPO / "data/exp3_gossipsub_capacity_runs.csv")
    rows = []
    for i, r in legacy[legacy.val_cap == 0].iterrows():
        for eta in TARGETS:
            # Archived samples at powers of two imply interval censoring only.
            fail = [k for k in [1, 2, 4, 8] if 1 - r[f"L_recv_K{k}"] < eta - 1e-12]
            ok = [k for k in [1, 2, 4, 8] if k not in fail]
            rows.append(
                dict(
                    row=i,
                    suite=r.suite,
                    schedule=r.schedule,
                    target=eta,
                    lower=max([0] + fail) + 1,
                    upper=min(ok) if ok else None,
                )
            )
    save(rows, "legacy_capacity_bounds.csv")
    radio = pd.read_csv(
        REPO / "experiments/physical_wireless/results_hardware/hw_exp_b3_trials.csv"
    )
    assert radio.offered_hop1_tx.eq(48).all()
    grouped = radio.groupby("policy")[
        [
            "offered_hop1_tx",
            "sent_hop1_confirmed",
            "total_unique_per_msg",
            "energy_total_j",
            "deliveries_per_joule",
        ]
    ].mean()
    save(grouped.reset_index(), "wireless_energy.csv")
    v = pd.read_csv(WAN / "transfer60-asia/verified/trials-audit.csv")
    z = v[v.analysis == "included"].copy()
    z["deadline"] = z.on_time / z.eligible
    assert z.groupby(["fleet", "block"]).size().eq(4).all()
    save(
        z.groupby(["fleet", "schedule"])
        .deadline.agg(["size", "mean", "std"])
        .reset_index(),
        "dedicated_transfer.csv",
    )
    dump(
        dict(
            legacy=len(legacy),
            uncapped=int((legacy.val_cap == 0).sum()),
            max_abs=float(legacy.stage_a_admit_abs_err.max()),
            transfer_assignments=len(v),
            transfer_included=len(z),
            wireless=len(radio),
        ),
        "communication_audit.json",
    )


if __name__ == "__main__":
    data = pd.read_parquet(OUT / "receiver_marginals.parquet")
    field(counterfactual(data))
    other()
