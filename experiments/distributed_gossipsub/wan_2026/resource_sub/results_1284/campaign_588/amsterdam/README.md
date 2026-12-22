# GossipSub · Pilot and first confirmation fleet

The 12 calibration trials and all 192 confirmation assignments on the original Amsterdam routes passed the quality checks. The remaining 384 trials are reported [separately for the Singapore routes](../singapore/README.md).

## What the first fleet showed

At the 43-slot setting, guided scheduling improved timely delivery by 12.82 percentage points over ordinary staggering. The paired 95% bootstrap interval was 11.17 to 14.58 points. The improvement relative to delay-aware scheduling was just 0.13 points, with an interval from −1.31 to 1.47. These results support a benefit over ordinary staggering on this deployment. They do not establish the proposed 25% slot saving over both baselines.

Each cell shows mean timely delivery and the number of blocks reaching 90% out of eight. A policy must reach the threshold on at least seven blocks per fleet. The planned three-deployment comparison on the original routes was unavailable after the site change.

| Total slots per 20 ms | Staggered | Delay-aware | Guided |
|---|---:|---:|---:|
| 35 | 73.78% · 0/8 | 89.24% · 4/8 | 88.74% · 3/8 |
| 43 | 81.53% · 0/8 | 94.22% · 8/8 | 94.35% · 8/8 |
| 64 | 95.98% · 8/8 | 99.72% · 8/8 | 99.57% · 8/8 |
| Unlimited | 100.00% · 8/8 | 99.90% · 8/8 | 100.00% · 8/8 |

The lowest tested qualifying budgets on this fleet were 43 slots for both guided and delay-aware scheduling, and 64 slots for staggering. The 32.8% difference concerns admission slots. It does not imply a corresponding reduction in cloud charges. No admission decision changed under the ±8 ms cross-host timing sensitivity.

## Queued receiver service

| Jobs/s per receiver | Staggered | Delay-aware | Guided | Delayed feedback |
|---|---:|---:|---:|---:|
| 40 | 52.26% · 0/8 | 56.42% · 0/8 | 55.52% · 0/8 | 53.09% · 0/8 |
| 41 | 97.17% · 8/8 | 96.31% · 7/8 | 98.28% · 7/8 | 96.57% · 8/8 |
| 46 | 97.91% · 8/8 | 99.48% · 8/8 | 99.82% · 8/8 | 99.85% · 8/8 |

The sharp transition between 40 and 41 jobs/s was common to all four schedules. Guided and feedback both passed at 41 under the conservative timing bound. Staggering fell to 6/8 at 41 and passed at 46 under that bound. At 41, the guided-minus-feedback difference was 1.71 percentage points with a descriptive interval of −0.62 to 3.42. There is no demonstrated guided service saving versus feedback on this fleet.

## Measurement and operational checks

- SFO2, NYC1, London and Amsterdam, one dedicated c-4 each. The machines communicated through WireGuard. Each trial had 32 logical peers and 800 messages. The denominator includes 31 non-origin recipients per message and treats missing deliveries as failures.
- Calibration recorded 297,352 timely pairs out of 297,600 within 140 ms of actual send. All 297,600 were eventually delivered. The first confirmation fleet supplied 4,761,600 additional eligible pairs.
- The largest observed pairwise clock envelope was 6.31 ms in calibration and 6.20 ms in confirmation. The worst per-host p95 publication errors were 0.33 and 0.35 ms, respectively. The measurement limits were 8 and 3 ms.
- The paired intervals in paired.csv resample the eight observed blocks together 4,000 times. They do not estimate variation across deployments.
- The first fleet ran 3.071 hours, calibration 0.255 hours. Estimated compute combined is $1.66 before any transfer or taxes. The next capacity check stopped before rental. The study then transferred the untouched assignments to a different region.
- [Pilot](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50734741893) · [Confirmation run](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50738060396) · [Frozen protocol](https://github.com/AI-MathPhys/temporal-network-curvature/tree/fbd3b603d26a64f4a2bdbc49da07af99ba55ff84/experiments/distributed_gossipsub/wan_2026/resource_sub/confirmation)
