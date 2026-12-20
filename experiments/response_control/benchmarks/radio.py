"""Aggregate every archived hardware trial by matched design and policy."""

from common_rc import REPO, pd, save


def run():
    base = REPO / "experiments/physical_wireless/results_hardware"
    rows = []
    for p in sorted(base.rglob("*trials.csv")):
        x = pd.read_csv(p)
        code = p.stem.removeprefix("hw_exp").removesuffix("_trials").strip("_")
        if code == "a":
            groups = ["n_tx", "period_ms"]
            arm = "condition"
            effort = "offered_packets"
            metric = "delivery_fraction"
        elif code == "6_7":
            groups = ["phase", "max_hops", "jammer_active"]
            arm = "strategy"
            effort = "offered_hop1_tx"
            metric = "mean_total_unique"
        elif code in ("b", "b2"):
            groups = ["topology_idx"] + (["bg_preset"] if code == "b2" else [])
            arm = "policy"
            effort = "offered_transmissions"
            metric = "unique_deliveries_per_msg"
        else:
            assert code == "b3"
            groups = ["topology_idx"]
            arm = "policy"
            effort = "offered_hop1_tx"
            metric = "total_unique_per_msg"
        for key, z in x.groupby(groups, dropna=False):
            for action, r in z.groupby(arm):
                rows.append(
                    dict(
                        study=code,
                        stratum="|".join(map(str, key)),
                        action=action,
                        n=len(r),
                        outcome=metric,
                        mean=r[metric].mean(),
                        equal=z[effort].nunique() == 1,
                        offered=r[effort].mean(),
                        joules=r.energy_total_j.mean(),
                        delivered_per_joule=r.deliveries_per_joule.mean(),
                        energy_n=r.energy_total_j.count(),
                    )
                )
    result = save(rows, "radio_strata.csv")
    print(
        result.groupby(["study", "action"])
        .agg(
            n=("n", "sum"),
            mean=("mean", "mean"),
            efficiency=("delivered_per_joule", "mean"),
        )
        .round(3)
    )


if __name__ == "__main__":
    run()
