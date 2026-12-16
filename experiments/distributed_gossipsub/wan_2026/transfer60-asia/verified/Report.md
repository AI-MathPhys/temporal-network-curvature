# GossipSub delivery across four regions

14 December 2026 · DigitalOcean · 128 peers · 140 ms deadline

Curvature-guided scheduling delivered the highest mean share on time on all three deployments. The gain over the independent delay-aware scheduler ranged from 7.03 to 7.93 percentage points. Guided scheduling also led at 200 ms and at the end of observation in each deployment. These results support transfer of the fitted schedules to replacement machines on these routes. They do not establish a universal law.

## On-time delivery

Each matched block uses the same intended topology for all four schedules. Each trial counts 800 publications to 127 eligible recipients each. Missing deliveries count as failures. Percentages below average over complete blocks within each deployment.

| Fleet | Blocks | Ordinary | Grouped | Delay-aware | Guided |
|---|---:|---:|---:|---:|---:|
| A | 16 | 77.42% | 79.28% | 80.63% | 87.66% |
| B | 25 | 77.00% | 81.20% | 81.14% | 89.07% |
| C | 16 | 77.38% | 80.92% | 81.87% | 89.65% |

## Matched differences

Each difference is guided minus the comparison schedule in percentage points. Wins count matched topologies with strictly more timely deliveries. There were no ties.

| Fleet | Comparison | Gain | Wins | 95% interval | Clock sensitivity | Adjusted p |
|---|---|---:|---:|---:|---:|---:|
| A | Ordinary | +10.25 | 16/16 | 8.23 to 12.12 | 7.02 to 12.32 | 9.155e-05 |
| A | Grouped | +8.39 | 16/16 | 7.31 to 9.48 | 6.57 to 10.19 | 9.155e-05 |
| A | Delay-aware | +7.03 | 15/16 | 5.17 to 8.82 | 5.29 to 8.71 | 9.155e-05 |
| B | Ordinary | +12.07 | 25/25 | 10.13 to 14.01 | 9.23 to 14.20 | 1.788e-07 |
| B | Grouped | +7.87 | 25/25 | 6.53 to 9.29 | 5.91 to 9.73 | 1.788e-07 |
| B | Delay-aware | +7.93 | 25/25 | 6.24 to 9.65 | 6.28 to 9.72 | 1.788e-07 |
| C | Ordinary | +12.26 | 16/16 | 10.07 to 14.29 | 9.58 to 14.30 | 9.155e-05 |
| C | Grouped | +8.73 | 15/16 | 6.44 to 10.90 | 7.08 to 10.84 | 0.0001221 |
| C | Delay-aware | +7.78 | 15/16 | 5.58 to 9.97 | 5.48 to 9.86 | 0.0001221 |

The tests use exact two-sided sign flips on paired counts, with Holm correction over three comparisons within each fleet. The marginal intervals resample whole networks 10,000 times with seed 60121427. The clock range allows ±8 ms for cross-worker timing. Every lower bound remains positive. The split into three fleets followed infrastructure failures, so these are separate analyses under the amended design. No pooled test was performed. The original single-deployment, 60-block test was not completed.

## Longer routes

Singapore-to-other-region and other-region-to-Singapore traffic accounts for 38,400 of 101,600 opportunities per trial. Endpoint regions describe the source and receiver, regardless of intermediate hops. All figures below are descriptive.

| Fleet | Singapore cross-region, guided at 140 ms | Delay-aware at 140 ms | Guided at 200 ms | Guided by end |
|---|---:|---:|---:|---:|
| A | 84.36% | 79.59% | 89.42% | 91.98% |
| B | 87.87% | 78.03% | 93.13% | 93.87% |
| C | 88.44% | 78.21% | 93.68% | 94.19% |

## Execution record

Each fleet used two dedicated c-4 VMs in each of San Francisco, New York, Singapore and London. WireGuard connected all 28 pairs. The workload had 16 publishers, 512-byte payloads, a 400 ms period, 40 sends per second in aggregate and a capacity of one message per 20 ms receiver window. The first fleet passed three readiness and nine calibration trials. Training used 450 periods. Schedules were frozen before the comparisons and reused unchanged on both replacement fleets. Each fleet ran different assigned blocks. Replacement fleets passed network and clock preflight without fresh training.

Of 252 planned assignments, 247 passed and were verified against 1,976 worker logs. The 247 include 12 setup and training trials, 228 comparison trials in 57 complete blocks, and seven valid trials in excluded blocks. Three further attempts were interrupted. The two unstarted trials belonged to the final excluded block. No trial was repeated.

- Orders 77–80 were excluded. The laptop entered standby during order 80, leaving a manifest without worker logs.
- Orders 181–184 were excluded. Three workers started clock sampling late at order 183. Order 184 ran on fleet C and was excluded with its block.
- Orders 249–252 were excluded. At order 250 one worker began sampling 0.882 seconds late. Automatic cleanup ended collection before 251 and 252.

Interruptions may select for better network conditions. Results are conditional on the tested placements, workload, calibration and complete blocks. Hardware and route changes prevent attributing differences between fleets to any one factor.

## Cost and audit

All study VMs and their temporary SSH key were removed after each deployment. Temporary OAuth access was revoked and the old token returned HTTP 401. The conservative estimate is $5.71 before tax, including a $4.30 reserve for earlier costs and charging all measured final-fleet outbound traffic at $0.01/GiB. This includes startup recovery. Actual billing and transfer allowances may differ. Cleanup estimates in results.json are cumulative snapshots and must not be added together.

Run `python verify.py` in the extracted folder to verify file hashes, block membership, paired differences and tests. The trial audit covers all 252 orders. The plan folder records the untouched initial design. The schedules file lists the phase offsets in milliseconds. File hashes identify the raw evidence retained locally. The archive omits raw logs, machine addresses and access material.
