# GossipSub capacity crossover · Independent confirmation

17 December 2026 Pacific time · [Frozen plan](https://github.com/AI-MathPhys/temporal-network-curvature/tree/738487de6ecf0ae2c900c52272332943bc980564/experiments/distributed_gossipsub/wan_2026/capacity48/confirmation) · [Study code](https://github.com/AI-MathPhys/temporal-network-curvature/tree/c931774a6dfd01d81c62a8e38a279df27038a794/experiments/distributed_gossipsub/wan_2026/capacity48)

**The predicted reversal met the predeclared threshold exactly.** A led at capacity one and B led at capacity two on the same 17 of 24 fresh topologies. All five decision criteria passed. The one-sided binomial tail was 0.03196 under a joint-win probability of 0.5 and independent blocks. One fewer joint win would have missed the threshold. This evidence concerns the two fixed schedules on these routes. Shared fleet conditions could correlate blocks. Three fleets cannot establish how often this result would hold across providers.

[Download the raw measurements (115 MB ZIP)](https://github.com/AI-MathPhys/temporal-network-curvature/releases/download/wan-confirm144-2026-12/tn-confirm144-measurements.zip) · [Checksums](archive.sha256) · [Replay instructions](#offline-reproduction)

## How the comparison works

The question is whether raising the number of messages a receiver can admit reverses which publisher schedule reaches more recipients by a deadline. A and B use the same publishers and traffic volume. They differ in the [offsets](../../phases.json) at which the 16 publishers send within each 400 ms cycle. For example, five publishers start together at 0 ms in A. In B, the first send is at 30 ms. Both schedules were fixed before this study.

Each deployment placed two shared 4-vCPU, 8 GiB workers in each of San Francisco, New York, Toronto and London. A WireGuard mesh carried traffic between the eight machines. Each worker hosted four logical peers. A matched block used the same intended graph and peer placement throughout. GossipSub formed a new live mesh for each trial.

Each receiver admits the first one or two offers per 20 ms window, or all offers in the unlimited control. An earlier offer can consume a place even if it is already late. We counted the first receipt at each non-origin peer within 140 ms of the actual send attempt. Missing receipts count as failures. Each publisher sent 50 messages of 512 bytes over 20 seconds, yielding 800 × 31 = 24,800 possible deliveries per trial.

The [locked analysis](../README.md) counted a win only if A beat B at capacity one **and** B beat A at capacity two in the same block. The test used topology blocks as its units. Ties and incomplete blocks earned no wins. We required 17 wins, at least seven complete blocks per fleet, positive mean advantages in both directions on every fleet, positive pooled lower bounds for both advantages and an absolute mean unlimited gap of at most one percentage point.

## What changed when capacity doubled

Each topology had six trials in randomized order. Every trial involved 32 peers, 16 publishers, 800 messages and a 140 ms deadline. Capacity limits refer to admissions per receiver per 20 ms window. Across the 144 trials, 115,200 messages yielded 3,571,200 possible recipient deliveries. The 48 pilot trials were excluded.

| Capacity | A on time out of 595,200 | B on time out of 595,200 | Mean advantage | Topologies won |
|---|---:|---:|---:|---:|
| One | 415,303 (69.78%) | 395,369 (66.43%) | A +3.35 pp | A 17/24 |
| Two | 522,177 (87.73%) | 562,731 (94.54%) | B +6.81 pp | B 24/24 |
| Unlimited | 595,200 (100%) | 595,200 (100%) | 0.00 pp | 24 ties |

The same B schedule won both capped comparisons on the seven remaining topologies. A's losses at capacity one ranged from 0.21 to 2.40 percentage points. Applying the caps after the fact to unlimited validator traffic predicted larger mean advantages of 11.80 and 11.79 points. Actual dissemination and that replay differ because live rejection can change forwarding and each trial forms a fresh mesh. This comparison alone cannot identify the mechanism.

![Paired differences for 24 topologies. B leads at capacity two in every row. A leads at capacity one in 17 rows.](crossover.png)

Each horizontal line connects the two capacity conditions on one topology. A line crossing zero indicates a reversal. The figure uses A minus B throughout. In the fleet table below, each column gives the advantage of the predicted winner. All differences are in percentage points (pp).

## Replication across sessions

| Fleet and run | Complete blocks | Joint wins | A minus B at one | B minus A at two | Strict joint wins |
|---|---:|---:|---:|---:|---:|
| [F1](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50207661872) | 8 | 5 | +2.71 pp | +7.48 pp | 5/7 |
| [F2](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50218119955) | 8 | 7 | +3.40 pp | +6.18 pp | 7/7 |
| [F3](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50232683541) | 8 | 5 | +3.94 pp | +6.78 pp | 5/5 |

All trials passed primary quality checks. Peak pairwise clock bound was 5.09 ms and peak pooled publication p95 was 1.15 ms. Six trials across five blocks exceeded the stricter per-host scheduling rule. Removing those entire blocks produced 17 joint wins in 19 blocks, with mean advantages of 4.64 and 6.91 points. All five dropped blocks were non-wins, so the primary analysis retains them. Under conservative deadline classification the mean advantages were still positive at 2.23 and 6.52 points. Only 15 of the 24 blocks retained both positive signs under that sensitivity calculation. The predeclared clock criterion uses the means.

## What the data files contain

- [trials.csv](trials.csv) lists all 144 measured assignments. The arm code combines the schedule and capacity, with 0 for unlimited. The columns pct, low and high give the observed, conservative and optimistic on-time delivery percentages under the cross-worker timing sensitivity of ±8 ms. The column included marks primary complete blocks.
- [blocks.csv](blocks.csv) identifies each topology by fleet and block. The columns gain1 and gain2 use A minus B and B minus A respectively. The lower columns subtract the competing schedule's optimistic estimate from the predicted winner's conservative estimate. The shadow columns apply the thresholds to the unlimited streams after collection.
- [analysis.json](analysis.json) contains the primary decision, all gates and both sets of block summaries. [deployments.csv](deployments.csv) includes the five setup-only deployments, which contributed zero trials. Zero recorded transfer for an early failure can mean no counter was captured.
- [files.csv](files.csv) lists SHA-256 digests for every ZIP member. Each trial folder contains eight original compressed worker event streams, one line per logical peer, with nanosecond event times relative to the trial start. Each folder also contains a sanitized manifest with the schedule and initial mesh, clock samples, resource counters and the summary used for cross-checking. Host endpoints are replaced by slot labels or ephemeral peer IDs. Clock server references are removed. Private SSH records, access material and deployment logs are excluded.

## Offline reproduction

Download the [release ZIP](https://github.com/AI-MathPhys/temporal-network-curvature/releases/tag/wan-confirm144-2026-12) and keep it compressed. From the repository root with Python 3.12, run the following command with the path to your download.

```sh
cd experiments/distributed_gossipsub/wan_2026/capacity48
python verify_confirmation.py /path/to/tn-confirm144-measurements.zip
```

The [verifier](../../verify_confirmation.py) uses only the Python standard library. It checks the archive and file hashes, rebuilds the worker slot labels in a temporary directory, checks schedules and graph assignments, recomputes event and clock metrics and compares both CSV tables and the full decision with the published values. Expected output ends with `confirmed 17 of 24 p = 0.03195732831954956`. The deployment costs and cleanup receipts are separate operational records. To redraw the figure, run `python confirmation/plot_results.py` with Matplotlib installed.

## Audit and cost

The three sessions used the same study source and worker binary. After the first setup failed, the controller added a private route check and limited retries to connection timeouts before the start manifest. Later dispatch revisions pinned the measurement code to F1 and checked its worker binary hash before renting. The [operations record](https://github.com/AI-MathPhys/temporal-network-curvature/tree/b46f1a0dd1f5511027343dd7d9714c79c78eb748/experiments/distributed_gossipsub/wan_2026/capacity48/confirmation) describes changes to startup handling and dispatch history. Five deployments ended before a single measurement, one during peer connection, one during SSH readiness and three during CPU qualification. Eight additional peer connection attempts across the successful fleets were retried before the controller wrote a start manifest. No measured trial was repeated. All raw logs were replayed locally and matched the hosted metrics.

Eight deployment receipts confirmed removal of each deployment's VMs and SSH key. Compute from setup through verified removal was approximately $1.73. Allowing $0.10 for recorded traffic at the overage rate gives about $1.83 before taxes. This is an estimate based on elapsed time and available network counters. The provider invoice may differ.

[Trial table](trials.csv) · [Matched blocks](blocks.csv) · [Decision and sensitivity calculations](analysis.json) · [Deployment accounting](deployments.csv)
