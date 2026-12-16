# GossipSub on eight shared-CPU workers

13 December 2026, Pacific time. Four regions, 809 assignments, 797 eligible trials, 103 complete seven-schedule comparisons out of 110. The primary endpoint is delivery within 140 ms in the 128-peer network with one admission per 20 ms window.

## Main result

Curvature-guided scheduling reached 94.15% on nine matched networks, compared with 78.67% for ordinary staggering. The gain was 15.48 percentage points, or 141,527 additional timely deliveries out of 914,400 opportunities per policy. This was the only comparison that cleared 0.05 after the three-test Holm correction.

| Competitor | Timely | Guided gain in percentage points | Wins | Exact p | Holm p |
|---|---:|---:|---:|---:|---:|
| Ordinary staggering | 78.67% | 15.48 | 9/9 | .0039 | .0117 |
| Region-grouped staggering | 91.72% | 2.43 | 7/9 | .0547 | .1094 |
| Delay-aware scheduling | 92.35% | 1.80 | 8/9 | .1094 | .1094 |

At capacity one, guided delivery was 90.64% at 32 peers and 85.30% at 64 peers. It beat ordinary staggering in all 28 eligible matched comparisons across the three scales. At 128 peers with capacity two, guided and delay-aware delivery were both above 99.9%. The evidence supports improving on ordinary staggering under contention. The advantage over the stronger alternatives remains uncertain. A dedicated-CPU replication focused on those alternatives would be the most informative follow-up.

## How to interpret the results

- DigitalOcean Premium Intel shared VMs, two each in San Francisco SFO3, New York NYC1, Toronto TOR1 and London LON1. Each had 4 vCPUs and 8 GiB. One VPC link was available. The study used 28 encrypted WireGuard links over public routes, including within each region.
- Every trial scheduled 16 publishers × 50 messages of 512 bytes over 20 seconds, with 15 seconds of warmup and 5 seconds of drain. Denominator per trial is 800 × (peers minus one). Missing deliveries count against reach. Time starts at the send attempt. The timing gate separately measures deviation from the intended schedule. A capacity of zero means unlimited.
- Three readiness trials and 36 calibration trials preceded 770 holdouts. Nine uncapped 32-peer calibration trials supplied 450 periods. All four phase vectors were frozen before holdouts. The grouped policy selects a region order and rotation. The delay-aware competitor uses median path delays to spread arrivals without reference to validator windows. The guided optimizer minimizes predicted overflow at capacity one. These policies are implementations specific to this experiment.
- After trial 6 and before looking at delivery outcomes, we recorded an amendment. The per-worker median and p95 publication limits of 1 and 3 ms became flags. The pooled 1 and 3 ms thresholds, 8 ms worst-pair clock bound, 1 ms drift limit, mesh and integrity checks remained mandatory. Strict sensitivity uses the original per-worker limits with the same fitted schedules. Results at 32 and 64 peers were inspected during the 128-peer stage. This did not change the schedule or stopping criteria.
- We retained all 809 assignments. Of 805 recomputed summaries, seven failed pooled timing and one had inconsistent timestamps. Trial 288 lacked final clock records, trial 499 lost its return connection and trials 762 and 763 lost synchronization during maintenance. None was rerun. All seven schedules must pass for a block to enter the paired analysis. This complete-block rule was applied after the first incomplete measurement. Invalid rows and valid rows in incomplete blocks are retained in trials.csv. The 797 eligible trials include 39 setup and calibration runs, 721 runs in complete blocks and 37 valid runs in incomplete blocks.
- Of 707 trials meeting the original thresholds, 68 whole blocks qualified overall. Just two primary blocks qualified. On those two, guided reached 97.21%, ordinary 79.22%, grouped 91.08% and delay-aware 92.76%. Treat these as descriptive. Shared CPU contention and missing blocks limit generalization.
- Exact two-sided sign-flip tests use paired differences across networks. The three primary comparisons use Holm correction. Other cells are exploratory. Clock lower and upper columns move cross-worker timestamps by ±8 ms in opposing directions. These are sensitivity bounds and do not measure sampling error.
- The estimated cost at teardown was $10.72 before tax using 12.12 hours at a rounded $0.768/hour plus 141.12 GiB at $0.01/GiB with no transfer allowance credited. The final invoice may differ. All eight VMs, the temporary link and SSH key were removed. Token revocation was verified.

## Files

Open report.html offline. delivery.csv contains all seven schedule means and block counts. comparisons.csv contains paired statistics and paired.csv contains individual matched differences. blocks.csv and trials.csv document eligibility and exclusions. timing.csv contains host timing and CPU data for the 805 summaries. The original protocol, phase lock, amendment and exclusion records accompany the analysis. Raw logs remain in the local measurements directory. From the campaign working directory, audit.py recomputes summaries and validates the phase lock. validate_pairs.py independently verifies primary tests using integer delivery counts.
