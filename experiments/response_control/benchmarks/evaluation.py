"""Matched evaluation and uncertainty summaries. No retuning on held-out outcomes."""

from candidate_interventions import ACTIONS
from causal_certification import uncertain
from common_rc import OUT, REPO, dump, json, np, pd, save, stream
from rank_regret import regret


def interval(x, label, level=0.95):
    x = np.asarray(x, dtype=float)
    x = x[np.isfinite(x)]
    assert len(x)
    boot = stream("paired", label).choice(x, (4000, len(x))).mean(1)
    l, h = np.quantile(boot, [(1 - level) / 2, (1 + level) / 2])
    return dict(n=len(x), mean=x.mean(), low=l, high=h)


def transport():
    rows = []
    details = []
    r = pd.read_csv(OUT / "prospective_validation.csv", dtype={"policy": str})
    for label, tag in [("all", "loopback"), ("batch", "batch")]:
        lock = json.loads((OUT / (tag + "_lock.json")).read_text())
        weights = np.array(lock["mixture"])
        n = len(weights)
        W = {name: np.eye(n)[j] for name, j in lock["policies"].items()}
        W["M"] = weights
        for scope in ["passing", "all"]:
            x = r[
                (r["mode"] == "reset") & (r.policy.astype(str).isin(map(str, range(n))))
            ].copy()
            ok = r[r["mode"] == "reset"].groupby("block").qc.all()
            if scope == "passing":
                x = x[x.block.isin(ok[ok].index)]
            assert x.block.nunique() >= lock["required"]
            for endpoint in ["y", "d"]:
                raw = x.pivot(
                    index="block",
                    columns="policy",
                    values=[f"{endpoint}{k}" for k in range(1, 5)],
                )
                Y = raw.values.reshape(len(raw), 4, n).transpose(0, 2, 1)
                loss = regret(Y.mean(0))
                idx = stream("transport", scope).integers(len(Y), size=(4000, len(Y)))
                sample = Y[idx].mean(1)
                sample_loss = sample.max(1, keepdims=True) - sample
                for name, w in W.items():
                    val = (w @ loss).max()
                    est = (w @ sample_loss).max(1)
                    out = dict(
                        menu=label,
                        scope=scope,
                        endpoint=endpoint,
                        method=name,
                        n=len(Y),
                        worst=val,
                        **{f"K{j + 1}": rate for j, rate in enumerate(w @ Y.mean(0))},
                    )
                    for competitor in "AB":
                        e = W[competitor]
                        diff = (e @ sample_loss).max(1) - est
                        lo, hi = np.quantile(diff, [0.00625, 0.99375])
                        out.update(
                            {
                                competitor + "_gain": (e @ loss).max() - val,
                                competitor + "_lo": lo,
                                competitor + "_hi": hi,
                            }
                        )
                    rows.append(out)
                rows.append(
                    dict(
                        menu=label,
                        scope=scope,
                        endpoint=endpoint,
                        method="oracle",
                        n=len(Y),
                        worst=0.0,
                        **{
                            f"K{j + 1}": rate for j, rate in enumerate(Y.mean(0).max(0))
                        },
                    )
                )
            y = (
                r[r["mode"] == "persistent"]
                if label == "all"
                else pd.read_csv(OUT / "switching.csv", dtype={"policy": str})
            )
            if scope == "passing":
                ok = y.groupby("block").qc.all()
                y = y[y.block.isin(ok[ok].index)]
            for metric in ["y", "d", "tail"]:
                for k in range(1, 5):
                    df = y.pivot(
                        index="block", columns="policy", values=metric + str(k)
                    )
                    control = sum(
                        df[str(j)] * w for j, w in enumerate(weights) if w > 0
                    )
                    delta = df.switch - control
                    details.append(
                        dict(
                            menu=label,
                            scope=scope,
                            endpoint=metric,
                            K=k,
                            static=control.mean(),
                            switch=df.switch.mean(),
                            **interval(delta, "switch"),
                        )
                    )
    save(rows, "prospective_summary.csv")
    save(details, "switching_summary.csv")


def cascades(src):
    data = pd.read_parquet(OUT / "cascade_results.parquet")
    rows = []
    bounds = []
    sens = []
    for (i, d, menu, p), x in data.groupby(["id", "d", "menu", "p"]):
        key = dict(id=i, d=d, p=p, menu=menu)
        x = x.reset_index(drop=True)
        methods = dict(
            twohop=x.lo, mid=(x.lo + x.hi) / 2, mc=x.mc_train, certificate=-x.upper
        )
        if p > 0:
            methods.update(local=x.local1, dmp=x.dmp, selective=x.local_margin)
        for name, criterion in methods.items():
            j = criterion.idxmax()
            r = x.loc[j]
            rows.append(
                dict(
                    key,
                    method=name,
                    action=r.action,
                    regret=(x.si.max() - r.si) / r.n,
                    lower=r.lower / r.n,
                    upper=r.upper / r.n,
                    benefit=r.benefit,
                    suppression=r.suppression,
                    localized=r.local_margin > 1e-10,
                    joint=(r.benefit > 0 and r.suppression > 0),
                    joint_one_point=r.benefit > 0.01 and r.suppression > 0.01,
                    certified=r.upper <= 1e-9,
                    pruned=int((x.lower > 1e-9).sum()),
                    candidates=len(x),
                )
            )
        if menu == "people" and p > 0:
            base = x.iloc[0]
            for r in x.itertuples():
                for gain in [
                    "same2",
                    "same3",
                    "same4",
                    "same5",
                    "memory2",
                    "distinct2",
                    "distinct3",
                    "distinct4",
                ]:
                    for harm in (
                        ["si", "sir25", "sir50"]
                        if not gain.startswith("distinct")
                        else ["si_multi"]
                    ):
                        sens.append(
                            dict(
                                key,
                                action=r.action,
                                desirable=gain,
                                adverse=harm,
                                benefit=(getattr(r, gain) - base[gain]) / r.n,
                                suppression=(base[harm] - getattr(r, harm)) / r.n,
                            )
                        )
    for (i, menu), x in data.groupby(["id", "menu"]):
        wide = lambda k: x.pivot(index="action", columns=["d", "p"], values=k)
        L = wide("lo") / wide("n")
        U = wide("hi") / wide("n")
        low, high = uncertain(L.values, U.values)
        for a, l, h in zip(L.index, low, high):
            bounds.append(
                dict(
                    id=i,
                    menu=menu,
                    action=a,
                    scenarios=len(L.columns),
                    lower=l,
                    upper=h,
                )
            )
    save(bounds, "robust_reach_bounds.csv")
    save(sens, "human_sensitivity.parquet")
    y = save(rows, "cascade_decisions.csv").merge(src)
    x = y.query('d==10 and p==.5 and menu=="probe" and method=="selective"')
    effects = []
    for col in ["benefit", "suppression", "joint", "joint_one_point", "localized"]:
        effects.append(
            dict(outcome=col, **interval(x.groupby("family")[col].mean(), col))
        )
    save(effects, "cascade_summary.csv")
    return dict(
        primary=len(x),
        localized=int(x.localized.sum()),
        joint=int(x.joint.sum()),
        one_point=int(x.joint_one_point.sum()),
        forward_both=int((x.localized & x.joint).sum()),
    )


def atlas(src):
    regs = pd.read_csv(OUT / "robust_regret_results.csv").merge(src)
    allsites = regs.query('part=="all" and role=="primary"')
    main = allsites.query("d==10 and budget==.20")
    held = pd.read_parquet(OUT / "heldout.parquet").merge(src)
    primary = held.query(
        'part=="test" and role=="primary" and id>=3 and d==10 and budget==.2'
    )
    result = []
    comparisons = []
    for menu, x in primary.groupby("menu"):
        for group, y in [("full", x), ("different", x[x.movable])]:
            frame = y.groupby(["family", "method"])[
                [
                    "worst",
                    "mean",
                    "plausible",
                    "wrong",
                    "excess",
                    "oracle_pure",
                    "oracle_mixed",
                ]
            ].mean()
            for m, v in frame.groupby("method"):
                w = v.mean().to_dict()
                w["grid_average"] = w.pop("mean")
                result.append(
                    dict(
                        menu=menu,
                        subset=group,
                        method=m,
                        records=y.id.nunique(),
                        families=len(v),
                        **w,
                    )
                )
            table = frame.worst.unstack()
            if table.empty:
                continue
            for test, ref in [
                ("pure", "scenario"),
                ("pure", "diversity"),
                ("mixed", "pure"),
                ("pure", "native"),
            ]:
                diff = table[ref] - table[test]
                comparisons.append(
                    dict(
                        menu=menu,
                        subset=group,
                        test=test,
                        reference=ref,
                        relative=diff.mean() / max(table[ref].mean(), 1e-15),
                        **interval(diff, "main"),
                    )
                )
    save(result, "heldout_summary.csv")
    save(comparisons, "paired_improvements.csv")
    choices = (
        allsites.query('menu=="open"')
        .groupby(["id", "budget"])
        .agg(
            horizons=("d", "size"),
            choices=("choice", "nunique"),
            max_regret=("pure", "max"),
            max_wrong=("max_loss", "max"),
        )
        .reset_index()
    )
    save(choices, "horizon_sensitivity.csv")
    return dict(
        pairs=len(allsites) // 12,
        networks=allsites.id.nunique(),
        families=allsites.family.nunique(),
        heldout=primary.id.nunique(),
        test_families=primary.family.nunique(),
        max_dual_gap=max(abs(regs.mixed - regs.dual)),
        max_linear_error=regs.linear_spread.max(),
        menus={
            k: dict(
                cases=len(x),
                moved=int((x.moved > 0).sum()),
                different=int((x.distinct > 1).sum()),
                ambiguous=int((~x.dominant).sum()),
                substantial=int((x.pure > 0.005).sum()),
                median=x.pure.median(),
                p95=x.pure.quantile(0.95),
                maximum=x.pure.max(),
            )
            for k, x in main.groupby("menu")
        },
    )


def animal():
    # Sensitivity to empirical shapes only. Zero-centered detection and a contrast on
    # the side-choice logit scale. Neither is a human parameter.
    ant = pd.read_csv(
        REPO / "data/fig45_exp1_ant_response_learning.csv"
    ).psi_concave_spline.to_numpy()
    env = pd.read_parquet(OUT / "envelopes.parquet")
    rows = []
    for r in env.query("d==10 and budget==.2").itertuples():
        k = r.ranks
        Y = 1 - np.stack(r.loss)
        t = -np.diff(
            np.c_[
                np.diff(np.c_[np.zeros(len(Y)), Y], axis=1) / np.diff(np.r_[0, k]),
                np.zeros(len(Y)),
            ],
            axis=1,
        )
        detection = t @ (ant[np.minimum(k, 60)] - ant[0])
        bird = 0.2364979102625 * Y[:, 0] + 0.03883111679102 * (1 - Y[:, 0])
        for j, name in enumerate(ACTIONS):
            rows.append(
                dict(
                    id=r.id,
                    action=name,
                    detection=detection[j] - detection[0],
                    choice_logit=bird[j] - bird[0],
                    outside_60=t[j, k > 60].sum(),
                )
            )
    save(rows, "shape_sensitivity.csv")


def run():
    src = pd.read_csv(OUT / "sources.csv")[["id", "role", "family", "domain"]]
    transport()
    animal()
    result = dict(
        atlas=atlas(src),
        cascades=cascades(src),
        field=json.loads((OUT / "communication_audit.json").read_text()),
    )
    field = result["field"]
    field["radio_all_archived"] = int(pd.read_csv(OUT / "radio_strata.csv").n.sum())
    field["robotarium"] = json.loads((OUT / "robotarium_summary.json").read_text())
    result["timing"] = {}
    for name, file, mode in [
        ("reset", "prospective_validation", "reset"),
        ("persistent", "prospective_validation", "persistent"),
        ("secondary", "switching", "batched"),
    ]:
        trials = pd.read_csv(OUT / (file + ".csv"))
        qc = trials[trials["mode"] == mode].groupby("block").qc.all()
        result["timing"][name] = dict(total=len(qc), passing=int(qc.sum()))
    dump(result, "summary.json")


if __name__ == "__main__":
    run()
