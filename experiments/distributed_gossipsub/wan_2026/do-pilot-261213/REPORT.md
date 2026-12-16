# Two-site GossipSub timing pilot

**13 December 2026 · San Francisco and New York · 57 completed trials · 45,600 publications**

The large difference between staggered and synchronized publishing survived all three timing shifts. The pilot does not establish a benefit from curvature-guided scheduling. At the proposed primary setting, ordinary staggering already reached almost every recipient by the deadline.

## Delivery within 140 ms

Each row below averages three trials with 32 peers and a limit of two accepted messages per receiver per 50 ms window. Each trial scheduled 800 messages from 16 publishers. There were 24,800 possible message–receiver pairs per trial. The ranges reflect the assumed clock error only. They are not statistical confidence intervals.

| New York start relative to San Francisco | Staggered | Synchronized | Smallest conservative paired advantage |
|---|---:|---:|---:|
| 8 ms earlier | 98.43% | 28.78–30.99% | 66.68 pp |
| Same nominal start | 99.89% | 27.77–29.24% | 69.66 pp |
| 8 ms later | 99.96% | 29.47–32.03% | 67.54 pp |

The last column takes the smallest of three paired differences at each shift, subtracting synchronized upper reach from staggered lower reach. The ordering held in all nine matched contrasts. The shifts changed actual publishing and receiver window start times together. Even a robust ranking can coexist with small changes in absolute reach. The staggered lower estimate differed by about 1.52 percentage points across shifts.

### Capacity and scale

| Peers | Limit per window | Schedule | Mean delivery over full window | Mean 140 ms reach |
|---:|---:|---|---:|---:|
| 32 | Unlimited | Each of four schedules | 100% | 100% |
| 32 | 1 | Staggered | 50.70% | 48.92–49.03% |
| 32 | 2 | Staggered | 99.91% | 99.89% |
| 32 | 2 | Random periodic | 82.26% | 70.35–70.94% |
| 32 | 2 | Bursty | 74.16% | 59.50–60.45% |
| 32 | 2 | Synchronized | 56.24% | 27.77–29.24% |
| 32 | 8 | Synchronized | 69.92% | 61.46–63.07% |
| 64 | 2 | Staggered | 99.80% | 99.80% |

These rows use zero injected shift. All four uncapped schedules reached 100% in all 12 uncapped 32-peer trials. The unchanged 400 ms period, 50 ms validation window and 140 ms deadline allowed a direct check without slowing the network workload.

## What to do next

Keep the 8 ms analysis for exploratory comparisons of large effects. Use a separate host-level publication check alongside the pooled check in future work. For smaller timing effects, obtain a tighter timing reference or show the conclusion survives the full uncertainty range. Retain the earlier 1 ms criterion for the original strict study. None of the 57 trials passed that stricter clock criterion.

At zero shift, 32 peers and capacity two, even perfect delivery could improve on the observed staggered mean by only about 0.11 percentage points. Increasing to 64 peers left about 0.20 points. Capacity one is also constrained. A receiver with one admission per 50 ms can admit at most 20 messages/s against the aggregate 40 messages/s before self-exclusion and edge effects. A delivery rate near half can therefore reflect a hard capacity ceiling.

The exploratory optimizer used nine new uncapped periodic runs, with 450 complete periods. It estimated 0.0700% validation overflow for guided scheduling and 0.0716% for uniform staggering at capacity two. The difference is only 0.0016 percentage points. This resampling calculation predicts validation overflow, not end-to-end reach. Its 5 ms search grid is finer than the allowed clock uncertainty. There were no live guided runs, no formal prediction lock, and no held-out tests. Before committing to a full study, use independent calibration to identify a setting where staggered losses reflect timing collisions and a guided improvement is measurable. Keep these pilot results separate.

## Measurement and deviations

- The design included the original 39 conditions with the revised timing check, 12 nonzero-shift comparisons and six capacity/scale checks. Replicates shared topology seeds across schedules. Actual GossipSub meshes can vary. Only three matched repetitions were available. The two VMs hosted multiple logical peers.
- The sampled pairwise clock estimate ranged from 4.35 to 6.57 ms. It sums the maximum chrony uncertainty observed on each host, plus measured drift. Each trial recorded 14 readings per host including 12 samples spaced about three seconds apart. This is a sampled estimate. No independent UTC reference verified the true error continuously.
- When reconstructing one-way time we added the receiver's programmed start offset and subtracted the publisher's. Same-VM timing used the common monotonic clock. For cross-site deliveries, the lower count requires observed time plus 8 ms to meet 140 ms. The upper count requires observed time minus 8 ms to meet 140 ms. Missing deliveries count as failures in both.
- All 57 completed trials passed the planned pooled gates. The maximum trial median was 0.3185 ms and maximum pooled p95 was 2.3394 ms. No publication failures or trace drops occurred. A separate per-host sensitivity check found NYC3 p95 above 3 ms in trials 20, 47 and 48, peaking at 4.21 ms. Only trial 48 belongs to the shift comparison. Removing that entire six-run block leaves two complete blocks and a minimum advantage of 66.94 percentage points.
- Each VM had four shared vCPUs and 8 GB RAM. SFO3 had Premium Intel, while NYC3 had regular shared CPU because the matching premium plan was unavailable. Maximum CPU steal over a measurement interval was 17.0% in New York and 2.45% in San Francisco. Host type and site cannot be separated here.
- Seven connection setup attempts failed before publication on the first 64-peer condition. A file-limit increase and paced dialing did not resolve them. Some peers required nine or ten connections to the same IP. A second build allowed ten connections on the two private addresses only for the affected topologies, trials 21–39 and 57. It restored the original startup pacing and file limit. A clock-sampler command error invalidated one additional 64-peer attempt before any usable event logs were saved. It was archived and the standalone condition repeated. All completed runs are retained.
- DigitalOcean reported zero Droplets after cleanup. The temporary VPC link and remote and local SSH keys were removed. The free default networks remain. About 52 and 51 minutes at $0.095 and $0.071 per hour, plus roughly 1.76 GiB of private outbound traffic at $0.01/GiB, put the estimated total near $0.16 before applicable taxes or credits. This is not a final invoice.

## Audit files

The results, cells, contrasts and hosts CSV files contain per-trial, grouped, paired and host-level measurements. The design SHA-256 is `d1e36c8108eac7f0d1b32fabceb5d744c4147e8a8b7fe6a575a3b4e83f08d093`. The earlier hardware plan and both connection amendments are retained alongside the final design. Raw files include network metadata and are intended for private review.

From the extracted archive directory, run `python shift_analysis.py` followed by `python shift_fit.py` with Python 3.12 and NumPy 2.5.5. These are offline analyses. The first checks raw file hashes, rebuilds the summaries and separately checks receiver windows and deadline counts. The second reproduces the exploratory fit and host sensitivity analysis.
