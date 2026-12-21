"""Grouped prediction, independent assignment contrasts, and ecological scope."""

from pathlib import Path
import sys, json, itertools as it
import numpy as np
import pandas as pd
from sklearn.model_selection import GroupKFold, LeaveOneGroupOut
from sklearn.linear_model import LogisticRegression, Ridge
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler
from sklearn.ensemble import ExtraTreesClassifier, ExtraTreesRegressor
from sources import check, BLUE, OUT

NBOOT = 10000
metrics = []
intervals = []
audit = {}


def save(name, rows):
    pd.DataFrame(rows).to_csv(OUT / (name + ".csv"), index=False, float_format="%.9g")


def interval(name, est, x):
    x = np.asarray(x)
    valid = x[np.isfinite(x)]
    lo, hi = np.quantile(valid, [0.025, 0.975])
    intervals.append(
        dict(test=name, estimate=est, lo=lo, hi=hi, valid=len(valid), attempted=len(x))
    )


def plant(d):
    return (
        d[["Block", "Row", "Plant.number"]]
        .astype({"Plant.number": "Int64", "Row": "Int64"})
        .astype("string")
        .fillna("?")
        .agg("/".join, axis=1)
    )


def prepare(raw):
    b = pd.read_csv(raw / BLUE)
    t = pd.read_csv(raw / "blue_priority.csv")
    b["plant"] = plant(b)
    t["plant"] = plant(t)
    v = ["Visitor" + str(k) for k in range(1, 16)]
    for d in [b, t]:
        assert (d[v].notna().sum(axis=1) == d.sumvisits).all()
        for mark in "HSB":
            d[mark] = d[v].eq(mark).sum(axis=1)
        assert (d.H + d.S + d.B == d.sumvisits).all()
        d["switches"] = [
            sum(u != w for u, w in zip(x, x[1:]))
            for x in d[v].apply(lambda r: r.dropna().tolist(), axis=1)
        ]
    linked = t.merge(b, on="Tag", suffixes=("", "_parent"), validate="one_to_one")
    assert len(linked) == len(t) == 214
    for k in ["plant", "Date", "FS", "Fresh.wgt", "sumvisits", *v]:
        assert (
            (linked[k] == linked[k + "_parent"])
            | (linked[k].isna() & linked[k + "_parent"].isna())
        ).all(), k
    audit.update(
        blue_rows=len(b),
        zero=int((b.sumvisits == 0).sum()),
        zero_unclassified=int(((b.sumvisits == 0) & b["SPEC.COM"].isna()).sum()),
        positive=int((b.sumvisits > 0).sum()),
        missing_plant=int(b["Plant.number"].isna().sum()),
        linked=len(linked),
        year_disagreements=int((linked.Year != linked.Year_parent).sum()),
        count_disagreements=int((t.TVN != t.sumvisits).sum()),
        date_year_disagreements=int(
            (linked.Date.str[-2:].astype(int) + 2000 != linked.Year_parent).sum()
        ),
        gapped_rows=int(
            ((b[v].isna().cummax(axis=1)) & b[v].notna()).any(axis=1).sum()
        ),
        weight_without_set=int(((b.FS == 0) & b["Fresh.wgt"].notna()).sum()),
    )
    t["Year"] = t.Tag.map(linked.set_index("Tag").Year_parent)
    b = b[(b.sumvisits > 0) & b["Plant.number"].notna()].copy()
    audit.update(plants=b.plant.nunique(), rows=len(b))
    return b.reset_index(drop=True), t.reset_index(drop=True)


def folds(g, k=None):
    if k is None:
        return list(LeaveOneGroupOut().split(g, groups=g))
    return list(GroupKFold(n_splits=k).split(g, groups=g))


def cv(dataset, design, y, groups, splits, features, binary=True, reference=None):
    y = np.asarray(y, float)
    pred = {key: np.full(len(y), np.nan) for key in features}
    idx = np.full(len(y), -1)
    for i, (a, b) in enumerate(splits):
        assert not set(a) & set(b)
        idx[b] = i
        for key, x in features.items():
            x = np.asarray(x, dtype=float)
            if x.ndim == 1:
                x = x[:, None]
            if binary and len(np.unique(y[a])) < 2:
                pred[key][b] = (y[a].sum() + 0.5) / (len(a) + 1)
                continue
            if key == "forest":
                cls = ExtraTreesClassifier if binary else ExtraTreesRegressor
                model = cls(
                    n_estimators=120,
                    min_samples_leaf=6,
                    random_state=42,
                    n_jobs=1,
                    max_features=1.0,
                )
            else:
                reg = (
                    LogisticRegression(C=0.5, max_iter=3000, tol=1e-8)
                    if binary
                    else Ridge(alpha=3.0)
                )
                model = make_pipeline(StandardScaler(), reg)
            model.fit(x[a], y[a])
            pred[key][b] = (
                model.predict_proba(x[b])[:, 1] if binary else model.predict(x[b])
            )
    keep = idx >= 0
    g = np.asarray(groups)[keep]
    loss = {}
    for key, z in pred.items():
        valid = z[keep]
        assert np.isfinite(valid).all()
        loss[key] = (y[keep] - valid) ** 2
        metrics.append(
            dict(
                dataset=dataset,
                split=design,
                model=key,
                n=keep.sum(),
                groups=len(np.unique(g)),
                folds=len(splits),
                measure="Brier" if binary else "RMSE",
                score=loss[key].mean() if binary else np.sqrt(loss[key].mean()),
                mae=np.mean(abs(y[keep] - valid)),
            )
        )
    if reference:
        unique, codes = np.unique(g, return_inverse=True)
        r = np.random.default_rng(8261).multinomial(
            len(unique), np.ones(len(unique)) / len(unique), size=NBOOT
        )

        def score(l):
            val = (r @ np.bincount(codes, weights=l)) / (r @ np.bincount(codes))
            return (l.mean(), val) if binary else (np.sqrt(l.mean()), np.sqrt(val))

        q, w = score(loss[reference])
        for key in loss:
            if key != reference:
                p, z = score(loss[key])
                interval(
                    dataset + "/" + design + "/" + key + " minus " + reference,
                    p - q,
                    z - w,
                )
    return pred


def yearly(d):
    old = d.Year == 2017
    new = (~old) & (~d.plant.isin(d[old].plant))
    return [(np.flatnonzero(old), np.flatnonzero(new))]


def blueberry(d):
    n = d.sumvisits.to_numpy(float)
    l = np.log(n)
    x = np.c_[l, l**2]
    cls = pd.get_dummies(d.Species).to_numpy(float)
    typ = np.c_[x, cls]
    dose = np.c_[typ, cls * l[:, None], cls * l[:, None] ** 2]
    marked = np.c_[dose, d.S / n, d.B / n, (d.S > 0) & (d.H > 0), (d.B > 0) & (d.H > 0)]
    order = np.c_[
        marked, d.Visitor1 == "S", d.Visitor1 == "B", d.switches / np.maximum(n - 1, 1)
    ]
    feat = {
        "count": x,
        "class_offset": typ,
        "class_dose": dose,
        "marks": marked,
        "order": order,
        "forest": np.c_[order, d.Year, pd.get_dummies(d.Block).to_numpy(float)],
    }
    for name, g, split in [
        ("plant", d.plant, folds(d.plant, 8)),
        ("block", d.Block, folds(d.Block)),
        ("cultivar", d.Species, folds(d.Species)),
        ("future", d.plant, yearly(d)),
    ]:
        cv(
            "blueberry",
            name,
            d.FS,
            g,
            split,
            feat,
            reference="count" if name in ["plant", "future"] else None,
        )
    old, new = yearly(d)[0]
    audit.update(
        train=len(old),
        future=len(new),
        train_plants=d.iloc[old].plant.nunique(),
        future_plants=d.iloc[new].plant.nunique(),
    )
    cells = []
    for arm, part in [
        ("2017", d.iloc[old]),
        ("future", d.iloc[new]),
        ("all2018", d[d.Year == 2018]),
        ("both", d),
    ]:
        for (g, k), sub in part.groupby(["Species", "sumvisits"]):
            cells.append(
                dict(
                    sample=arm,
                    cultivar=g,
                    visits=k,
                    n=len(sub),
                    plants=sub.plant.nunique(),
                    set=int(sub.FS.sum()),
                    rate=sub.FS.mean(),
                )
            )
    save("dose", cells)
    allocate(d.iloc[old], d.iloc[new], d[d.Year == 2018])


def rates(d):
    return d.groupby(["Species", "sumvisits"]).FS.mean().unstack()[[1, 2, 3]]


def boot_rates(d, seed):
    rng = np.random.default_rng(seed)
    result = {}
    for g, sub in d.groupby("Species"):
        counts = (
            sub.groupby(["plant", "sumvisits"])
            .FS.agg(["sum", "size"])
            .unstack(fill_value=0)
        )
        w = rng.multinomial(len(counts), np.ones(len(counts)) / len(counts), size=NBOOT)
        with np.errstate(invalid="ignore"):
            result[g] = (
                w
                @ counts["sum"][[1, 2, 3]].to_numpy()
                / (w @ counts["size"][[1, 2, 3]].to_numpy())
            )
    return result


def allocate(train, test, alltest):
    h = rates(train)
    gains = (h[3] - h[1]).sort_values(ascending=False)
    first, last = gains.index[0], gains.index[-1]
    audit.update(selected_high=first, selected_low=last)
    contrasts = []
    for split, d in [("train", train), ("future", test), ("all2018", alltest)]:
        r = rates(d)
        b = boot_rates(d, 735)
        for g in r.index:
            interval(
                split + "/second difference/" + g,
                r.loc[g, 1] - 2 * r.loc[g, 2] + r.loc[g, 3],
                b[g][:, 0] - 2 * b[g][:, 1] + b[g][:, 2],
            )
        for a, c in it.combinations(gains.index, 2):
            ref = r.loc[a, 3] + r.loc[c, 1]
            u = b[a][:, 2] + b[c][:, 0]
            for name, left, right in [
                ("reverse", 1, 3),
                ("equal", 2, 2),
                ("extra", 3, 3),
            ]:
                alt = r.loc[a, left] + r.loc[c, right]
                v = b[a][:, left - 1] + b[c][:, right - 1]
                contrasts.append(
                    dict(
                        sample=split,
                        three=a,
                        one=c,
                        primary=int(a == first and c == last),
                        comparator=name,
                        assigned=ref,
                        alternative=alt,
                        difference=ref - alt,
                    )
                )
                interval("/".join([split, a, c, name]), ref - alt, u - v)
    save("contrasts", contrasts)
    # Equal flower counts by class. Each of the six assignments uses 1,2,3 exactly once.
    perms = list(it.permutations([1, 2, 3]))
    scores = lambda r: np.array(
        [sum(r.loc[g, k] for g, k in zip(h.index, p)) for p in perms]
    )
    x = scores(h)
    y = scores(rates(test))
    save(
        "permutations",
        [
            dict(
                zip(["blue_rose", "powder_blue", "snowchaser"], p),
                training=x[i],
                future=y[i],
                selected=int(x[i] == max(x)),
            )
            for i, p in enumerate(perms)
        ],
    )
    # Compare the training-selected plan to the smallest budget attaining
    # its target, taking 3 per cultivar as the fixed reference.
    rows = []
    for costs in it.product([1, 2, 3], repeat=3):

        def value(r):
            return sum(r.loc[g, k] for g, k in zip(h.index, costs))

        rows.append(
            dict(
                zip(["blue_rose", "powder_blue", "snowchaser"], costs),
                budget=sum(costs),
                train=value(h),
                future=value(rates(test)),
            )
        )
    grid = pd.DataFrame(rows)
    grid["best_train"] = grid.train == grid.groupby("budget").train.transform("max")
    save("budget", grid)
    threshold = 0.95 * grid.loc[grid.budget == 9, "train"].iloc[0]
    pick = (
        grid[grid.best_train & (grid.train >= threshold)].sort_values("budget").iloc[0]
    )
    audit.update(
        budget=int(pick.budget),
        training_ratio=pick.train / h[3].sum(),
        future_ratio=pick.future / rates(test)[3].sum(),
    )


def sequence(t):
    scores = []
    for target, d in [("weight", t[t["Fresh.wgt"].notna()]), ("set", t)]:
        d = d[d["SPEC.COM"] == "MX"].copy()
        assert (
            d.Block.nunique() == d.Year.nunique() == 1
            and (d.V1D + d.rem_d == d.duration).all()
        )
        y = d["Fresh.wgt" if target == "weight" else "FS"].to_numpy()
        h = d.H.to_numpy()
        s = d.S.to_numpy()
        duration = d.duration.to_numpy() / 60
        first = d.V1D.to_numpy() / 60
        rest = d.rem_d.to_numpy() / 60
        start = (d.Visitor1 == "S").to_numpy(float)
        dose = h + s
        base = np.c_[dose, s / dose, duration]
        timed = np.c_[base, first]
        # Duration after first visit is mechanically order-linked. Compare with
        # the same first-visit time decomposition without its identity.
        feat = {
            "count": dose,
            "composition": np.c_[dose, s / dose],
            "duration": base,
            "first": np.c_[base, start],
            "order_duration": np.c_[base, start, start * duration],
            "split_time": timed,
            "order_rest": np.c_[timed, start, start * rest],
            "history": np.c_[
                timed, start, start * rest, d.switches / np.maximum(dose - 1, 1)
            ],
            "forest": np.c_[timed, start, d.switches],
        }
        pred = cv(
            "mixed_" + target,
            "plant",
            y,
            d.plant,
            folds(d.plant),
            feat,
            binary=target == "set",
            reference="duration",
        )
        overlap = d.groupby(["H", "S"]).Visitor1.transform("nunique") == 2
        audit[target + "_mixed"] = len(d)
        audit[target + "_plants"] = d.plant.nunique()
        audit[target + "_strata"] = d.groupby(["H", "S"]).ngroups
        audit[target + "_shared_strata"] = d[overlap].groupby(["H", "S"]).ngroups
        audit[target + "_overlap"] = int(overlap.sum())
        audit[target + "_positive"] = int(d.FS.sum())
        if target == "weight":

            def rmse(key, mask):
                return np.sqrt(np.mean((pred[key][mask] - y[mask]) ** 2))

            for name, mask in [
                ("all", np.ones(len(d), bool)),
                ("overlap", overlap.to_numpy()),
                ("date_consistent", d.Date.str.endswith("18").to_numpy()),
            ]:
                for key in feat:
                    scores.append(
                        dict(
                            sample=name,
                            model=key,
                            n=int(mask.sum()),
                            rmse=rmse(key, mask),
                        )
                    )
            # Sensitivity using the authors' first-identity x subsequent-time
            # parameterization, with no invented outcomes outside support.
            X = np.c_[np.ones(len(d)), rest, start, start * rest]
            coef = np.linalg.lstsq(X, y, rcond=None)[0]
            grp, code = np.unique(d.plant, return_inverse=True)
            w = np.random.default_rng(398).multinomial(
                len(grp), np.ones(len(grp)) / len(grp), size=NBOOT
            )[:, code]
            grams = np.einsum("na,nb->nab", X, X).reshape(len(d), -1)
            boot = (
                np.linalg.pinv((w @ grams).reshape(-1, 4, 4))
                @ (w @ (y[:, None] * X))[:, :, None]
            ).squeeze(-1)
            for minute in [1, 5]:
                interval(
                    "first S minus H after " + str(minute) + " min",
                    coef[2] + minute * coef[3],
                    boot[:, 2] + minute * boot[:, 3],
                )
                audit["rest_near_" + str(minute)] = {
                    i: int(((abs(rest - minute) <= 0.5) & (start == k)).sum())
                    for k, i in enumerate(["H", "S"])
                }
            audit["ols_interaction_g_min"] = coef[3]
            audit["ols_crossover_min"] = -coef[2] / coef[3]
            audit["mixed_year"] = int(d.Year.iloc[0])
            # Out-of-plant split sensitivity, losing the ambiguous calendar row entirely.
            ix = np.flatnonzero(d.Date.str.endswith("18").to_numpy())
            cv(
                "dated_weight",
                "plant",
                y[ix],
                d.plant.iloc[ix],
                folds(d.plant.iloc[ix]),
                {k: np.asarray(v)[ix] for k, v in feat.items() if k != "forest"},
                False,
            )
    save("mixed", scores)


def apple(raw):
    m = pd.read_csv(raw / "survival-data.csv")
    m = m[m.treatment == "Visited"].copy()
    m.farm = m.farm.str.lower()
    ids = ["farm", "year", "flower stigma"]
    assert m.groupby(ids)["number of visits"].nunique().max() == 1
    assert m.groupby(ids + ["stigma ID", "variable"]).size().max() == 1
    wide = (
        m.groupby(ids + ["number of visits", "variable"])["pollen value"]
        .mean()
        .unstack()
        .reset_index()
    )
    assert wide[["TotPollen", "PTB"]].notna().all().all()
    a = pd.read_csv(raw / "fruit-set.csv").query("Treatment=='V'").copy()
    b = (
        pd.read_csv(raw / "seed-count.csv")
        .query("treatment=='v'")
        .rename(columns={"no of visits": "number of visits"})
    )
    curves = []
    plans = []
    compare = []
    for endpoint, d, target in [
        ("pollen", wide, "TotPollen"),
        ("base_tubes", wide, "PTB"),
        ("fruit", a, "final"),
        ("seeds", b, "seeds"),
    ]:
        d = d.copy()
        d.farm = d.farm.str.lower()
        n = d["number of visits"].to_numpy(int)
        f = d.farm
        y = d[target].to_numpy()
        x = np.log(n)
        cv(
            "apple_" + endpoint,
            "farm",
            y,
            f,
            folds(f),
            {
                "constant": np.ones(len(d)),
                "count": np.c_[x, x * x],
                "forest": np.c_[x, d.year],
            },
            endpoint == "fruit",
        )
        for name, sub in [
            ("all", d),
            ("train", d[d.year == 2017]),
            ("test", d[d.year == 2018]),
        ]:
            z = sub.groupby("number of visits")[target].agg(["size", "sum", "mean"])
            for k, v in z.iterrows():
                curves.append(
                    dict(
                        endpoint=endpoint,
                        sample=name,
                        dose=int(k),
                        n=v["size"],
                        total=v["sum"],
                        mean=v["mean"],
                    )
                )
            for label, i, j in [("spread", 3, 3), ("concentrate", 1, 5)]:
                plans.append(
                    dict(
                        endpoint=endpoint,
                        sample=name,
                        allocation=label,
                        yield_pair=z.loc[i, "mean"] + z.loc[j, "mean"],
                    )
                )
        # Within-orchard contrasts use only fully supported farms.
        for (year, farm), g in d.groupby(["year", "farm"]):
            z = g.groupby("number of visits")[target].mean()
            if {1, 3, 5} <= set(z.index):
                compare.append(
                    dict(
                        year=year,
                        farm=farm,
                        endpoint=endpoint,
                        spread_minus_concentrate=2 * z.loc[3] - z.loc[1] - z.loc[5],
                    )
                )
    save("apple", curves)
    save("apple_plans", plans)
    save("apple_support", compare)


def restoration(raw):
    a = pd.read_excel(raw / "kaiser.xlsx", sheet_name=0)
    b = pd.read_excel(raw / "kaiser.xlsx", sheet_name=1)
    assert a.iloc[:, :5].equals(b.iloc[:, :5])
    assert not a.duplicated(["Network ID", "Plant species ID"]).any()
    assert a.groupby("Site").Month.nunique().eq(8).all() and a.Site.nunique() == 8
    assert a.groupby("Site").Treatment.nunique().eq(1).all()
    x = a.iloc[:, 6:].to_numpy()
    y = b.iloc[:, 6:].to_numpy()
    assert (
        (a.columns == b.columns).all() and np.isfinite(x).all() and np.isfinite(y).all()
    )
    assert np.array_equal(x > 0, y > 0)
    q = b.iloc[:, :6].copy()
    q.columns = ["status", "site", "month", "web", "plant", "flowers"]
    q["visits"] = x.sum(axis=1)
    q["frequency"] = y.sum(axis=1)
    q["rate"] = q.frequency / q.flowers
    q["partners"] = (x > 0).sum(axis=1)
    networks = []
    for (arm, site, month, web), sub in q.groupby(["status", "site", "month", "web"]):
        ix = sub.index
        networks.append(
            dict(
                status=arm,
                site=site,
                month=month,
                network=web,
                plants=len(sub),
                pollinators=int((x[ix].sum(axis=0) > 0).sum()),
                visits=sub.visits.sum(),
                links=sub.partners.sum(),
                frequency=sub.frequency.sum(),
                mean_plant_rate=sub.rate.mean(),
                unvisited=(sub.visits == 0).mean(),
            )
        )
    z = pd.DataFrame(networks)
    save("webs", z)
    sites = (
        z.groupby(["status", "site"])
        .mean(numeric_only=True)
        .drop(columns="month")
        .reset_index()
    )
    save("sites", sites)
    measures = []
    for k in sites.columns[2:]:
        v = sites[k].to_numpy()
        obs = v[:4].mean() - v[4:].mean()
        assert sorted(set(sites.status[:4])) == ["Restored"]
        contrasts = [
            2 * (v[list(ix)].mean() - v.mean()) for ix in it.combinations(range(8), 4)
        ]
        measures.append(
            dict(
                metric=k,
                restored=v[:4].mean(),
                unrestored=v[4:].mean(),
                delta=obs,
                tail_fraction=np.mean(np.abs(contrasts) >= abs(obs) - 1e-10),
            )
        )
    save("site_comparison", measures)
    focal = "Canthium_b Nepenthes Timoneus Roscheria Phoenicophorium Nephrosperma Erythroxylum Memecylon Mimusops Paragenipa".split()
    w = (
        q[q.plant.isin(focal)]
        .groupby(["status", "plant", "site"])
        .agg(
            months=("web", "size"),
            visits=("visits", "sum"),
            rate=("rate", "mean"),
            degree=("partners", "mean"),
        )
        .reset_index()
    )
    assert w.plant.nunique() == 10
    save("focal", w)
    audit.update(
        webs=len(z),
        plant_months=len(q),
        ecological_visits=int(x.sum()),
        plant_codes=q.plant.nunique(),
        pollinators=x.shape[1],
        focal_site_pairs=len(w),
    )


if __name__ == "__main__":
    raw = check(Path(sys.argv[1]))
    b, t = prepare(raw)
    blueberry(b)
    sequence(t)
    apple(raw)
    restoration(raw)
    save("metrics", metrics)
    save("intervals", intervals)
    (OUT / "audit.json").write_text(json.dumps(audit, indent=2) + "\n")
    print(audit)
