"""Independent arithmetic and support checks on the published aggregates."""

from sources import OUT
import pandas as pd
import numpy as np
import json
from itertools import product


def table(name):
    return pd.read_csv(OUT / (name + ".csv"))


def verify():
    info = json.loads((OUT / "audit.json").read_text())
    assert info["linked"] == 214 and info["year_disagreements"] == 56
    assert info["positive"] - info["missing_plant"] == 1304
    f = table("dose")
    cells = {}
    for sample, n in [("2017", 561), ("future", 668), ("both", 1304)]:
        a = f[f["sample"] == sample]
        assert a.n.sum() == n
        assert np.allclose(a["set"] / a.n, a.rate)
        cells[sample] = a.pivot(index="cultivar", columns="visits", values="rate")
    gains = cells["2017"][3] - cells["2017"][1]
    a, b = gains.idxmax(), gains.idxmin()
    assert (a, b) == ("Snowchaser", "Blue Rose")
    future = cells["future"]
    z = (
        table("contrasts")
        .query("sample=='future' and primary==1")
        .set_index("comparator")
    )
    for k, i, j in [("reverse", 1, 3), ("equal", 2, 2), ("extra", 3, 3)]:
        p = future.loc[a, 3] + future.loc[b, 1]
        q = future.loc[a, i] + future.loc[b, j]
        assert np.isclose(z.loc[k, "assigned"], p) and np.isclose(
            z.loc[k, "difference"], p - q
        )
    assert z.loc["equal", "difference"] < 0 < z.loc["reverse", "difference"]
    q = table("budget")
    assert len(q) == 27
    for row in q.itertuples():
        dose = (row.blue_rose, row.powder_blue, row.snowchaser)
        assert sum(dose) == row.budget
        assert np.isclose(
            sum(future.iloc[i, k - 1] for i, k in enumerate(dose)), row.future
        )
    target = q.loc[q.budget == 9, "train"].iloc[0] * 0.95
    assert q[q.train >= target].budget.min() == info["budget"] == 5
    assert info["training_ratio"] > 0.95 > info["future_ratio"]
    matched = table("matched_cells")
    r = matched.query("sample=='all' and matching=='plant_day' and low==1 and high==3")
    assert (
        r.used.tolist() == [184, 105, 37] and (r.lo95 < 0).all() and (r.hi95 > 0).all()
    )
    assert table("same_composition").n.tolist() == [9, 0, 0]
    assert (
        int(table("apple").query("sample=='all' and endpoint=='fruit'").total.sum())
        == 18
    )
    assert table("webs").visits.sum() == 12235
    assert table("webs").groupby("site").size().tolist() == [8] * 8
    assert table("focal").plant.nunique() == 10
    bench = json.loads((OUT / "timing.json").read_text())
    assert bench["stream_sources"] == 324 and bench["realizations"] == 2592
    assert (
        bench["si_errors"]
        == bench["dmp_unit_errors"]
        == bench["group_mode0_errors"]
        == 0
    )
    assert bench["exact_error"] < 1e-12 and bench["legacy_differences"] == 36
    # Signed curvature, including changing first slopes and negative increments.
    rng = np.random.default_rng(606)
    curves = np.column_stack([np.zeros(3), rng.normal(size=(3, 7))])
    for c in product(range(8), repeat=3):
        doses = np.array(c)[:, None]
        excess = np.maximum(0, doses - np.arange(1, 7))
        value = curves[np.arange(3), c].sum()
        assert np.isclose(
            value, np.dot(c, curves[:, 1]) + (excess * np.diff(curves, n=2)).sum()
        )
    print(
        "Verified support, contrasts, budget search, visit ordering, timing and 512 signed-response identities."
    )


if __name__ == "__main__":
    verify()
