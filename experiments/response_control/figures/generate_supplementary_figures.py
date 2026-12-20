from figures.generate_main_figure import (
    OUT,
    blue,
    dark,
    export,
    gray,
    green,
    orange,
    pd,
    plt,
    title,
)


def main():
    fig, axes = plt.subplots(2, 2, figsize=(8.8, 5.95))
    fig.subplots_adjust(hspace=0.57, wspace=0.42)
    a, b, c, d = axes.flat
    title(a, "a", "Where schedules can change")
    z = pd.read_csv(OUT / "robust_regret_results.csv").query(
        "id<354 and part=='all' and budget==.2 and d==10"
    )
    for j, name in enumerate(["open", "binned", "strict"]):
        x = z[z.menu == name]
        v = [(x.moved > 0).sum(), (x.pure > 1e-10).sum(), (x.pure > 0.005).sum()]
        for k, (y, color) in enumerate(zip(v, [gray, blue, orange])):
            a.barh(
                j,
                y,
                color=color,
                height=0.56,
                label=["Any edit", "Conflict", "Above 0.5 pp"][k] if j == 0 else None,
            )
    a.set_yticks(range(3), ["Open", "Within bin", "Same time"])
    a.set(xlabel="Networks at 10 μ (of 349)", ylim=(-0.6, 3.05))
    a.legend(loc="upper left", ncol=3, handlelength=1, columnspacing=1)
    title(b, "b", "When one slot suffices")
    x = (
        pd.read_csv(OUT / "uncapped_arrivals.csv")
        .query("study=='shared_809' and primary")
        .sort_values("block")
    )
    for name, label, color in [
        ("staggered", "Staggered", gray),
        ("delay_aware", "Delay-aware", orange),
        ("curvature_guided", "Guided", green),
    ]:
        b.plot(
            range(1, 11),
            x[x.schedule == name].k1 * 100,
            "o-",
            color=color,
            label=label,
            ms=3,
            lw=1,
        )
    b.axhline(90, c=dark, ls=":", lw=0.9)
    b.set(
        xlabel="Uncapped matched block", ylabel="Admission at K = 1 (%)", ylim=(61, 98)
    )
    b.legend(loc="lower center", ncol=3, columnspacing=0.7, handlelength=1)
    title(c, "c", "Admission and deadline delivery")
    x = pd.read_csv(OUT / "mixture_transfer.csv").query(
        "study=='confirm_144' and scope=='all' and policy=='pilot_mix'"
    )
    for j, r in enumerate(x.itertuples()):
        c.plot([r.low * 100, r.high * 100], [j, j], lw=1, c=blue)
        c.scatter([r.gain_best_pure * 100], [j], c=blue, s=22)
    c.axvline(0, c=gray, ls="--", lw=0.8)
    c.set_yticks(range(3), ["Fixed arrivals", "Live admission", "Live deadline"])
    c.invert_yaxis()
    c.set(xlabel="Regret reduction vs best fixed rule (pp)", ylim=(2.5, -0.5))
    title(d, "d", "Variable service and finite queues")
    q = pd.read_parquet(OUT / "queue_results.parquet").query('load=="varying"')
    for name, label, color in [
        ("pace", "Pacing", gray),
        ("delay", "Delay-aware", orange),
        ("guided", "Guided", blue),
        ("queue", "Queue-aware", green),
    ]:
        v = q[q.policy == name].groupby("buffer").deadline.mean()
        d.plot(range(3), v * 100, "o-", c=color, label=label, ms=3)
    d.set_xticks(range(3), ["2", "8", "32"])
    d.set(ylim=(30, 88), ylabel="Deadline delivery (%)", xlabel="Packets in system")
    d.legend(loc="best", ncol=2, columnspacing=0.7, handlelength=1, fontsize=6.4)
    export(fig, "response_limits")


if __name__ == "__main__":
    main()
