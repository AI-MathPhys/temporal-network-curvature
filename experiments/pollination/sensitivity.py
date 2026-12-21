"""Secondary checks after the primary results. No outcome-dependent retuning."""

from study import (
    prepare,
    check,
    Path,
    pd,
    np,
    sys,
    yearly,
    rates,
    boot_rates,
    save,
    it,
    cv,
    metrics,
    folds,
    interval,
    intervals,
)


def main(raw):
    d, t = prepare(raw)
    train, test = yearly(d)[0]
    u = d.iloc[train].copy()
    v = d.iloc[test].copy()
    h = rates(u)
    species = list(h.index)
    x = rates(v)
    # Expected loss when two cultivars are aliased.
    # Classes in one indistinguishable pair must receive their two doses
    # in an unbiased random order. Report the best utility after this averaging.
    plans = list(it.permutations([1, 2, 3]))

    def value(q, p):
        return sum(q.loc[g, n] for g, n in zip(species, p))

    loss = []
    for sample, r in [("training", h), ("future", x)]:
        values = np.array([value(r, p) for p in plans])
        for i, j in it.combinations(range(3), 2):
            aliased = []
            for p in plans:
                a = list(p)
                a[i], a[j] = p[j], p[i]
                aliased.append(0.5 * (value(r, p) + value(r, a)))
            loss.append(
                dict(
                    sample=sample,
                    class1=species[i],
                    class2=species[j],
                    best=values.max(),
                    anonymous_best=max(aliased),
                    gap=values.max() - max(aliased),
                    range=values.max() - values.min(),
                    all_gap=values.max() - values.mean(),
                )
            )
    save("coarsening", loss)
    # Paired within-plant contrasts and sensitivity to coding conflicts.
    synth = []
    for name, g in [("training", u), ("future", v), ("all", d)]:
        for c, sub in g.groupby("Species"):
            cells = sub.pivot_table(
                index="plant", columns="sumvisits", values="FS", aggfunc="mean"
            )
            for i, j in [(1, 3), (1, 2), (2, 3)]:
                z = (cells[j] - cells[i]).dropna()
                synth.append(
                    dict(
                        sample=name,
                        cultivar=c,
                        low=i,
                        high=j,
                        plants=len(z),
                        within=z.mean(),
                        raw=sub.loc[sub.sumvisits == j, "FS"].mean()
                        - sub.loc[sub.sumvisits == i, "FS"].mean(),
                    )
                )
    save("within_plant", synth)
    d0 = d[~((d.FS == 0) & d["Fresh.wgt"].notna())]
    q = rates(d0.iloc[yearly(d0)[0][1]])
    other = boot_rates(v, 735)
    a, b, c = (other[g] for g in species)
    ratio = (a[:, 0] + b[:, 0] + c[:, 2]) / (a[:, 2] + b[:, 2] + c[:, 2])
    interval(
        "holdout relative yield for five vs nine",
        float((x.iloc[0, 0] + x.iloc[1, 0] + x.iloc[2, 2]) / x[3].sum()),
        ratio,
    )
    intervals.append(
        dict(
            test="drop FS weight conflicts",
            estimate=float(
                (q.iloc[2, 2] - q.iloc[2, 0]) - (q.iloc[0, 2] - q.iloc[0, 0])
            ),
            lo=np.nan,
            hi=np.nan,
            attempted=0,
            valid=0,
        )
    )
    z = d.sumvisits.to_numpy()
    g = pd.get_dummies(d.Species).to_numpy(float)
    log = np.log(z)
    forest = np.c_[
        z, d.S / z, d.B / z, d.Year, pd.get_dummies(d.Block).to_numpy(float), g
    ]
    # Compare identical flexible learners with and without order separately.
    views = {
        "class_only": g,
        "plant_dose": np.c_[
            g,
            log,
            log**2,
            g * log[:, None],
            g * log[:, None] ** 2,
            pd.get_dummies(d.plant).to_numpy(float),
        ],
    }
    for name, group, split in [
        ("plant", d.plant, folds(d.plant, 8)),
        ("future", d.plant, yearly(d)),
    ]:
        cv("supplement", name, d.FS, group, split, views)
        for tag, features in [
            ("unordered", forest),
            (
                "with_order",
                np.c_[
                    forest,
                    d.Visitor1 == "S",
                    d.Visitor1 == "B",
                    d.switches / np.maximum(z - 1, 1),
                ],
            ),
        ]:
            cv(tag, name, d.FS, group, split, {"forest": features})
    # Explicitly check mixed-order support in the other cultivar records.
    supports = []
    for key, sub in d.groupby("Species"):
        mix = sub[(sub[["H", "S", "B"]] > 0).sum(axis=1) > 1]
        overlap = mix.groupby(["H", "S", "B"]).Visitor1.transform("nunique") > 1
        supports.append(
            dict(
                cultivar=key,
                total=len(sub),
                mixed=len(mix),
                both_orders=int(overlap.sum()),
                plants=mix[overlap].plant.nunique(),
            )
        )
    save("order_support", supports)
    save("sensitivity", metrics)
    save("uncertainty", intervals)
    # T8 identity versus brute force for all 36 pairs using the future means.
    for p, q in it.product(plans, repeat=2):
        delta = 0.0
        for g, i, j in zip(species, p, q):
            r = np.r_[0.0, x.loc[g].to_numpy()]
            delta += (i - j) * r[1] + sum(
                (max(i - m, 0) - max(j - m, 0)) * np.diff(r, n=2)[m - 1] for m in [1, 2]
            )
        assert abs(value(x, p) - value(x, q) - delta) < 1e-12


if __name__ == "__main__":
    main(check(Path(sys.argv[1])))
