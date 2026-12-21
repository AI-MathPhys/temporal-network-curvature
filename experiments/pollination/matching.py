"""Overlap audit after seeing the difference between pooled and paired curves."""

from study import prepare, check, Path, np, sys, yearly, save


def main(raw):
    d, t = prepare(raw)
    u, v = yearly(d)[0]
    out = []
    for arm, frame in [("all", d), ("train", d.iloc[u]), ("future", d.iloc[v])]:
        for name, sub in frame.groupby("Species"):
            for label, keys in [
                ("plant", ["plant"]),
                ("plant_year", ["plant", "Year"]),
                ("plant_day", ["plant", "Year", "Date"]),
                ("plant_day_first", ["plant", "Year", "Date", "Visitor1"]),
            ]:
                for lo, hi in [(1, 3), (1, 2), (2, 3)]:
                    eligible = sub[sub.sumvisits.isin([lo, hi])]
                    a = (
                        eligible.groupby(keys + ["sumvisits"])
                        .FS.agg(["size", "mean"])
                        .unstack()
                    )
                    paired = a.dropna()
                    cells = paired["mean"]
                    size = paired["size"]
                    g = paired.index.get_level_values("plant").to_numpy()
                    count = len(np.unique(g))
                    delta = cells[hi] - cells[lo]
                    info = size[lo] * size[hi] / (size[lo] + size[hi])
                    fixed = low = high = np.nan
                    if count:
                        fixed = np.average(delta, weights=info)
                    if count >= 5:
                        num = (info * delta).groupby(level="plant").sum().to_numpy()
                        den = info.groupby(level="plant").sum().to_numpy()
                        w = np.random.default_rng(3829).multinomial(
                            count, np.ones(count) / count, size=10000
                        )
                        low, high = np.quantile((w @ num) / (w @ den), [0.025, 0.975])
                    out.append(
                        dict(
                            sample=arm,
                            cultivar=name,
                            matching=label,
                            low=lo,
                            high=hi,
                            eligible=len(eligible),
                            used=int(size.sum().sum()),
                            plants=count,
                            strata=len(paired),
                            positive=int((delta > 0).sum()),
                            negative=int((delta < 0).sum()),
                            pooled=eligible[eligible.sumvisits == hi].FS.mean()
                            - eligible[eligible.sumvisits == lo].FS.mean(),
                            equal=delta.mean(),
                            fixed=fixed,
                            lo95=low,
                            hi95=high,
                        )
                    )
    save("matched_cells", out)
    # Match the measured mixed weights without borrowing across compositions.
    m = t[(t["SPEC.COM"] == "MX") & t["Fresh.wgt"].notna()]
    checks = []
    for keys in [["H", "S"], ["H", "S", "plant"], ["H", "S", "plant", "Date"]]:
        supported = m.groupby(keys).Visitor1.transform("nunique") == 2
        s = m[supported]
        checks.append(
            dict(
                strata=" + ".join(keys),
                mixed=len(m),
                n=int(supported.sum()),
                groups=s.groupby(keys).ngroups,
                plants=s.plant.nunique(),
            )
        )
    save("same_composition", checks)


if __name__ == "__main__":
    main(check(Path(sys.argv[1])))
