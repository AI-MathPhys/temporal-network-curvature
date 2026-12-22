# GossipSub across three continents

**All 384 Singapore assignments passed measurement checks. The proposed 25% saving in receiver admission slots was not demonstrated.** The strongest result was at 64 slots on the one uninterrupted deployment. Guided delivery reached 90% in seven of eight blocks, compared with six for delay-aware scheduling and four for ordinary staggering. Guided fell to five under the conservative clock bound. All three uncapped controls passed seven of eight blocks even under that bound.

## Reading the evidence

- **Fixed resource comparison.** At 43 slots on F2, guided exceeded delay-aware by 6.34 percentage points (descriptive 95% paired interval 2.98 to 9.68) and ordinary staggering by 3.20 points (−0.72 to 6.81). No policy reached 90% in any intact block at 43 slots. On F3a, guided trailed delay-aware by 6.80 points (−13.02 to −0.54). F3b has only two intact blocks and the mean difference was −1.13 points. The direction of the effect varied across deployments.
- **Threshold comparison.** The primary criterion requires a conservative guided budget at least 25% below both optimistic baseline budgets. No finite guided budget on F2 met the conservative criterion. At 64 slots the optimistic delay-aware baseline passed seven blocks and staggering passed six. The required thresholds cannot be established on this grid. Resource savings are undetermined. This does not establish that savings are zero.
- **Queued service.** None of the four schedules reached 90% timely delivery in any intact block at 40, 41 or 46 jobs/s. These data cannot identify a qualifying service rate. At 46 jobs/s on F2 the delay-aware mean was 82.48%, compared with 79.85% for guided.
- **Transfer from Amsterdam.** On the earlier Amsterdam fleet the lowest tested qualifying admission budgets were 43 for both guided and delay-aware and 64 for staggering. Singapore replaced Amsterdam while the original calibration, phases, allocations and deadline remained fixed. The new trials test how well that configuration transferred. Changes in topology, machines and time also separate the deployments, so a difference cannot be attributed solely to geography. The Amsterdam and Singapore results are kept separate.
The [696-trial follow-up](../../campaign_696/README.md) used fresh calibration data and held allocations constant across policies.

## Trial accounting and timing

[First Singapore run](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50859282154) · [Final 64 assignments](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50922875082) · [Split analysis rule](https://github.com/AI-MathPhys/temporal-network-curvature/blob/f0ff2f1b63e3de39b29ce2043ec7637071e64f4d/experiments/distributed_gossipsub/wan_2026/resource_sub/continuation/split.md)

Each deployment used four dedicated c-4 machines in San Francisco, New York, London and Singapore. Each trial used 32 logical peers and 16 publishers. The 307,200 publications produced 9,523,200 eligible non-origin pairs. Count first completion within 140 ms of actual send. Missing and late deliveries count as failures. Cross-host sensitivity uses 132 and 148 ms, with same-host pairs held at 140 ms.

F2 completed 192 trials. F3a completed 128, then the pre-start uncertainty check reached 6.6799 ms against a 6.5 ms limit. No start occurred for assignment 129 on those machines. A fresh deployment, F3b, ran only the remaining 64. The in-trial pairwise bound was 8 ms and the per-host p95 publication error limit was 3 ms. All assignments passed. The original schedule and worker hashes matched, with no duplicate or omitted assignments.

The split affected block 6 of F3. All 24 trials from that block remain in the data and are excluded from paired comparisons, leaving 360 trials across 15 intact blocks. Only F2 supports the original 7-of-8 test. F3a and F3b are descriptive and are never combined to qualify. Intervals use 4,000 paired resamples of the observed topology blocks within each deployment. They do not estimate between-deployment uncertainty or correct for multiple comparisons. Intervals are omitted for F3b because only two intact blocks remain.

## Costs and files

All cleanup receipts passed, and the account check found zero active VMs and zero study SSH keys. At $0.50 per four-machine hour the three Singapore deployments cost an estimated $3.36 in compute. Including the pilot and Amsterdam gives approximately $5.02 for all 588 assignments before transfer and taxes. These estimates use setup through cleanup times. They are not a billing statement.

- `trials.csv` contains all 384 trials. Filter on `included` for matched analyses. `valid` indicates measurement quality.
- `comparisons.csv` records mean timely percentages, paired differences in percentage points, intervals and block counts under the three timing assumptions. Only F2 has a formal conservative pass flag.
- `endpoints.csv` gives counts by ordered site pair, including split-block trials. `verification.json` contains deployment checks. The last recorded traffic counters are approximate.
## Measurements by deployment

Each cell gives mean timely delivery and the number of intact blocks that reached 90%. Columns use the same blocks within each row. In T4 the resource is the total receiver admission slots per 20 ms. In T6 it is the FIFO service rate in jobs per second per receiver. T4 uses policy-specific slot allocations, so differences reflect both scheduling and allocation.

### F2 · 192 trials, 8 intact blocks

| Test | Resource | Staggered | Delay-aware | Guided | Feedback |
|---|---:|---:|---:|---:|---:|
| T4 | 35 | 64.81% · 0/8 | 65.73% · 0/8 | 69.54% · 0/8 | — |
| T4 | 43 | 74.78% · 0/8 | 71.63% · 0/8 | 77.98% · 0/8 | — |
| T4 | 64 | 89.42% · 4/8 | 89.11% · 6/8 | 92.33% · 7/8 | — |
| T4 | uncapped | 97.58% · 7/8 | 95.03% · 7/8 | 94.22% · 7/8 | — |
| T6 | 40 | 36.12% · 0/8 | 36.32% · 0/8 | 34.78% · 0/8 | 32.59% · 0/8 |
| T6 | 41 | 65.34% · 0/8 | 67.49% · 0/8 | 57.51% · 0/8 | 61.78% · 0/8 |
| T6 | 46 | 76.67% · 0/8 | 82.48% · 0/8 | 79.85% · 0/8 | 78.68% · 0/8 |

Maximum pairwise clock bound 3.886 ms. Worst host p95 publication error 0.201 ms.

### F3a · 128 trials, 5 intact blocks

| Test | Resource | Staggered | Delay-aware | Guided | Feedback |
|---|---:|---:|---:|---:|---:|
| T4 | 35 | 63.08% · 0/5 | 62.88% · 0/5 | 59.44% · 0/5 | — |
| T4 | 43 | 70.50% · 0/5 | 72.40% · 0/5 | 65.60% · 0/5 | — |
| T4 | 64 | 84.92% · 0/5 | 90.74% · 3/5 | 89.49% · 2/5 | — |
| T4 | uncapped | 90.59% · 4/5 | 91.58% · 3/5 | 96.14% · 5/5 | — |
| T6 | 40 | 31.00% · 0/5 | 33.64% · 0/5 | 30.53% · 0/5 | 27.23% · 0/5 |
| T6 | 41 | 70.82% · 0/5 | 58.61% · 0/5 | 60.70% · 0/5 | 46.35% · 0/5 |
| T6 | 46 | 81.03% · 0/5 | 76.12% · 0/5 | 74.01% · 0/5 | 80.56% · 0/5 |

Maximum pairwise clock bound 6.550 ms. Worst host p95 publication error 0.186 ms.

### F3b · 64 trials, 2 intact blocks

| Test | Resource | Staggered | Delay-aware | Guided | Feedback |
|---|---:|---:|---:|---:|---:|
| T4 | 35 | 57.78% · 0/2 | 67.94% · 0/2 | 61.18% · 0/2 | — |
| T4 | 43 | 66.42% · 0/2 | 73.56% · 0/2 | 72.43% · 0/2 | — |
| T4 | 64 | 86.66% · 1/2 | 97.74% · 2/2 | 94.07% · 2/2 | — |
| T4 | uncapped | 94.86% · 2/2 | 93.34% · 1/2 | 89.64% · 1/2 | — |
| T6 | 40 | 41.60% · 0/2 | 36.98% · 0/2 | 34.97% · 0/2 | 31.42% · 0/2 |
| T6 | 41 | 65.74% · 0/2 | 61.33% · 0/2 | 59.24% · 0/2 | 56.95% · 0/2 |
| T6 | 46 | 75.57% · 0/2 | 75.71% · 0/2 | 72.53% · 0/2 | 75.45% · 0/2 |

Maximum pairwise clock bound 2.794 ms. Worst host p95 publication error 0.158 ms.

## Where uncapped deliveries missed the deadline

This exploratory breakdown uses all three uncapped T4 policies on intact blocks. It groups pairs by publisher and recipient locations. Messages may have passed through other places. Each entry gives timely deliveries as a percentage of eligible pairs. Missing deliveries count against the deadline. The table describes endpoints and cannot isolate propagation delay from forwarding or other mechanisms.

| Deployment | Same host | Different hosts outside Singapore | Singapore to or from another site | Eventual delivery, all pairs |
|---|---:|---:|---:|---:|
| F2 | 94.12% | 99.51% | 92.59% | 100.00% |
| F3a | 89.33% | 99.10% | 88.45% | 100.00% |
| F3b | 93.53% | 99.40% | 85.29% | 100.00% |
