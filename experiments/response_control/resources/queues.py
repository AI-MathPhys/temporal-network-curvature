"""Stress the static critical-speed criterion under model error and feedback."""

import numpy as np
import pandas as pd
from numba import njit
from settings import DATA, stream
from traffic import N, R, T, D, design, fixed, feedback_plan, phases, planned, POLICIES
from service import required

SPEED = [115, 130, 145, 160, 175, 190, 205, 230, 260]
C = 12


@njit(cache=True)
def drain(begin, end, speed, arr, job, qsize, queue, comp, left, cap, clip):
    # Events may cross boundaries. Incoming equal-time jobs use stable message order.
    for j in range(R):
        t = begin
        while t < end - 1e-14:
            nxt = end
            item = -1
            for i in range(len(arr)):
                if arr[i, j] >= t and arr[i, j] < nxt:
                    item = i
                    nxt = arr[i, j]
            if qsize[j] > 0:
                idx = queue[j, 0]
                finish = t + left[idx, j] / speed[j]
                if finish <= nxt:
                    t = finish
                    comp[idx, j] = t
                    left[idx, j] = 0.0
                    qsize[j] -= 1
                    for k in range(qsize[j]):
                        queue[j, k] = queue[j, k + 1]
                    continue
                left[idx, j] -= (nxt - t) * speed[j]
            if item < 0:
                break
            t = nxt
            arr[item, j] = -1.0
            if qsize[j] == cap or (
                clip and nxt + job[item, j] / speed[j] > end + 1e-12
            ):
                comp[item, j] = np.inf
                continue
            queue[j, qsize[j]] = item
            qsize[j] += 1
            left[item, j] = job[item, j]
        if clip:
            for k in range(qsize[j]):
                idx = queue[j, k]
                if left[idx, j] < 1e-9:
                    comp[idx, j] = end
                else:
                    comp[idx, j] = np.inf
                left[idx, j] = 0.0
            qsize[j] = 0


def play(name, plans, mode, nominal, delay, units, noise, s):
    cap = 8 if mode in ["buffer", "pool"] else N * C
    clip = mode == "clip"
    intensity = np.ones_like(noise) if mode in ["clip", "fifo"] else noise
    jobs = units.reshape(-1, 1) * 0.5 * intensity
    comp = np.full_like(jobs, -1.0)
    rem = np.zeros_like(jobs)
    queue = np.zeros((R, N * C), int)
    q = np.zeros(R, int)
    arr = np.full_like(jobs, -1.0)
    times = np.zeros_like(delay)
    speeds = []
    for cy in range(C + 8):
        if cy < C:
            # Only realized unfinished work is used. Future route jitter is hidden.
            state = rem.sum(0)
            x = (
                plans[name]
                if name != "feedback"
                else phases(feedback_plan(nominal, state, s, units[cy]))
            )
            at = cy * T + x[:, None] + delay[cy]
            times[cy] = at
            arr[cy * N : (cy + 1) * N] = at
        for tick in range(4):
            t = (cy * 4 + tick) * 0.02
            state = rem.sum(0)
            weight = (1 + state) / (1 + state).mean() if mode == "pool" else np.ones(R)
            v = s * (0.25 + 0.75 * weight)
            speeds.append(v)
            drain(
                t,
                (cy * 4 + tick + 1) * 0.02,
                v,
                arr,
                jobs,
                q,
                queue,
                comp,
                rem,
                cap,
                clip,
            )
        if cy >= C and (comp >= 0).all():
            break
    assert (comp >= 0).all()
    latency = comp - np.repeat(np.arange(C) * T, N)[:, None]
    exact = np.nan
    if mode in ["fifo", "variable"]:
        # With the realized trace fixed, heterogeneous service demands also invert exactly.
        from service import spectrum

        crit = []
        d = np.repeat(np.arange(C) * T + D, N)
        for j in range(R):
            t = times[:, :, j].ravel()
            order = t.argsort(kind="stable")
            crit.append(spectrum(t[order], jobs[order, j], d[order]))
        r = np.concatenate(crit)
        exact = required(r, [0.9])[0]
        assert abs(np.mean(r <= s) - np.mean(latency <= D)) < 1e-10
    return dict(
        admission=np.isfinite(comp).mean(),
        deadline=(latency <= D).mean(),
        p95_ms=np.quantile(latency[np.isfinite(latency)], 0.95) * 1000,
        exact90=exact,
        peak=np.max(speeds),
        throughput=np.isfinite(comp).sum() / (C * T),
    )


def run():
    rows = []
    for b in range(48):
        nominal, actual, work = design("model", b, C)
        plans = fixed(nominal, work, C)
        rng = stream("service-variation", b)
        noise = rng.lognormal(-0.5 * 0.35**2, 0.35, (C * N, R))
        noise *= np.repeat(rng.permutation(np.tile([0.70, 1.30], C // 2)), N)[:, None]
        preds = {a: planned(x, nominal, work) for a, x in plans.items()}
        for name in POLICIES:
            for mode in ["clip", "fifo", "variable", "buffer", "pool"]:
                for s in SPEED:
                    r = play(name, plans, mode, nominal, actual, work, noise, s)
                    rows.append(
                        dict(
                            block=b,
                            policy=name,
                            mode=mode,
                            speed=s,
                            predicted=preds.get(name, np.nan),
                            **r,
                        )
                    )
        if b % 4 == 0:
            print(b, flush=True)
    df = pd.DataFrame(rows)
    df.to_parquet(DATA / "queue_extension.parquet", index=False, compression="zstd")
    df["met"] = df.deadline >= 0.9
    df.groupby(["mode", "policy", "speed"])[
        ["met", "deadline", "p95_ms", "throughput", "admission", "peak"]
    ].mean().reset_index().to_csv(DATA / "queue_extension.csv", index=False)


if __name__ == "__main__":
    run()
