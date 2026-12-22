# GossipSub scheduling on the Singapore routes

**Locally calibrated scheduling improved timely delivery relative to reusing the Amsterdam schedule.** Across six admission budgets on each of two uninterrupted deployments, the average gain was 5.36 and 5.68 percentage points. The independent delay-aware schedule performed about as well as the locally guided schedule. The test did not establish a 25% resource saving.

![Measured delivery curves and paired calibration differences](SG696.png)

## Primary comparison

The network used one dedicated c-4 machine in each of San Francisco, New York, London and Singapore. Training location labels identify the calibration traces. All new measurements used the same four sites. Within each topology block, all four policies used identical per-receiver allocations at each of 40, 48, 56, 64, 72 and 80 total admission slots per 20 ms. Each block also included an uncapped run per policy.

Each trial used a fresh mesh of 32 peers, 16 publishers and 800 publications. Timely delivery means first completion by 140 ms after the actual send attempt among all 24,800 eligible message–recipient pairs per trial. Missing, late and rejected pairs fail. The primary estimate averages the local-minus-transferred difference over six finite budgets within each block and then over intact blocks within one deployment. Uncapped controls are separate.

| Deployment | Blocks | Staggered | Singapore delay-aware | Amsterdam guided | Singapore guided | Local minus transferred, pp (95% interval) |
|---|---:|---:|---:|---:|---:|---:|
| F1 | 8 | 79.95% | 87.02% | 80.06% | 85.42% | +5.36 (+2.83 to +8.19) |
| F2a | 3 | 77.66% | 81.59% | 79.77% | 83.19% | +3.42 (−1.72 to +7.47) |
| F2b | 4 | 80.86% | 85.20% | 83.90% | 84.68% | +0.78 (−1.42 to +2.30) |
| F3 | 8 | 80.37% | 89.56% | 83.76% | 89.43% | +5.68 (+2.91 to +8.49) |

F2a and F2b are separate descriptive segments. The 95% intervals use 4,000 paired resamples of topology blocks within each deployment. They describe observed topology variation. They do not capture the variation of a fresh calibration or establish a population effect over deployments. The Amsterdam schedule used the earlier 12-trial calibration, while the Singapore schedule used 24 new trials. Geography, training sample size and the calibration period differ, so this comparison cannot isolate the effect of geography alone.

## Secondary comparisons and sensitivity

- On F1 and F3 respectively, Singapore guided exceeded staggering by 5.47 points (2.74 to 8.17) and 9.06 points (7.07 to 10.99). Against local delay-aware scheduling, differences were −1.61 points (−5.19 to 1.26) and −0.12 points (−2.80 to 2.63). This leaves an advantage over the independently calibrated competitor unproven. These comparisons were not adjusted for multiplicity.
- The prespecified average conceals differences by budget. At 48 slots the local guided gain over Amsterdam was 10.49 and 11.60 points on F1 and F3. At 80 slots the corresponding differences were −3.89 and +6.21 points. The average benefit did not hold at every resource setting.
- For cross-host completions, using 132 ms or 148 ms for both schedules retained the direction of the primary average difference on both complete deployments. The deliberately adverse comparison of local at 132 ms versus transferred at 148 ms gives approximately −0.42 points on F1 and +1.04 points on F3. Same-host timing stays at 140 ms. A positive worst-case margin was not universal.
- Reliability required at least 90% timely delivery on seven of eight scheduled topologies per deployment, with a passing uncapped control and a passing high budget. Local guided passed only 4/8 and 5/8 uncapped controls on F1 and F3 at the nominal deadline. At 80 slots it passed 3/8 and 7/8. No schedule met both conditions at the nominal deadline on either complete deployment. The interrupted second deployment cannot qualify under the three-deployment rule. No robust percentage saving can be inferred. Blank thresholds in the CSV mean undetermined.

## Integrity and operations

[Calibration](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50939271869) · [Readiness stop](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50944713959) · [F1](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50946524951) · [F2a](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50982018387) · [F2b](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/51002705325) · [F3](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/51029233177)

All 696 assignments ran once. The 24 calibration trials and 672 confirmation trials produced 556,800 publications. All 36 topology seeds were new. The audit checked frozen schedule and worker hashes, manifests, clock records, publication timing, log checksums, and deployment and teardown order. One initial launch stopped before any trial. Calibration cleanup used a verified local fallback after a missing dependency. Subsequent cleanups ran in GitHub Actions.

F2 stopped before assignment 97 because the 6.5 ms pre-start check did not recover within ten minutes. A replacement fleet measured only assignments 97–224. Its first trial exceeded the 8 ms in-trial uncertainty limit at 9.21 ms. This was the only quality miss. The affected fourth block spanned both sets of machines. All 28 trials from that block were retained and excluded from the paired analysis. Final counts are 695 quality passes and 644 matched confirmation trials across 23 intact topology blocks, with 15,971,200 eligible pairs. The unit of comparison is the topology block.

Estimated compute was $6.38 at $0.50 per four-machine hour, including the unsuccessful startup. Recorded outbound traffic totaled approximately 46 GiB up to the last budget checks. Transfer and taxes depend on the provider’s bill. No active VMs or study SSH keys remained.

## Reproduction

Run `python plot.py` in this directory with Matplotlib installed to regenerate the [figure](SG696.pdf). See the [combined data guide](../README.md) for the numeric measurements and reproducible comparisons. The [original study](../../transfer696/README.md) contains the frozen design. Its [audit](../../transfer696/audit.py) reads the operator archives.
