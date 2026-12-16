# GossipSub second calibration · San Francisco and New York

**13 December 2026 · 52 live trials · 41,600 publications · 32 logical peers on two shared-CPU VMs**

The frozen guided schedule improved delivery by 24.85 percentage points over the original alternating-city baseline. A simple change to the order and offset of evenly spaced publishers recovered much of the difference. The guided schedule still improved on that stronger control by 1.47 points. This smaller gain is the more informative benchmark for further research.

[Explore the matched trials and publishing schedules](comparison.html)

## Delivery within 140 ms

| Separate matched comparisons | Baseline | Guided | Guided gain | Gain allowing for clock error | Wins |
|---|---:|---:|---:|---:|---:|
| Ordinary stagger, alternating cities | 75.013% | 99.866% | +24.853 pp | +24.519 to +24.882 pp | 10/10 |
| Stagger grouped by city, rotated 15 ms | 98.288% | 99.762% | +1.474 pp | +1.456 to +1.479 pp | 10/10 |

Each comparison used ten fresh topology seeds with randomized order within each matched pair. The two sets ran sequentially on the same machines and used different seeds. Compare arms within a row. The guided phase vector stayed fixed throughout. Each arm had 248,000 possible deliveries. The main comparison recorded 186,032 on time for the baseline and 247,667 for guided. The follow-up recorded 243,754 and 247,410 respectively, a difference of 3,656. Even the smallest paired lower bound favored guided by 20.42 points in the main comparison and 0.14 points in the follow-up.

The exact two-sided paired sign-flip test on the observed times gave p = 2/1,024 = 0.001953 for each comparison separately. The analysis treats each topology pair as one replicate. These exploratory p-values are unadjusted for multiple comparisons. The clock ranges allow for cross-host timing error only and say nothing about population sampling uncertainty. The same direction held in every pair even under the adverse clock classification.

## How the setting was selected

The two DigitalOcean Premium Intel workers each had four shared vCPUs and 8 GB RAM, one in SFO3 and one in NYC3. Each hosted 16 peers including eight publishers. We retained the 400 ms publisher period, 512-byte payloads, 40 messages per second in aggregate and 140 ms deadline. A receiver admitted one message per fixed window. The new 20 ms window allows up to 50 admissions per second. This leaves room for collisions to matter even with enough average capacity. The previous pilot used two admissions per 50 ms for its main comparison.

| Window | Ordinary stagger, mean on-time reach over two trials |
|---:|---:|
| 8 ms | 96.95% |
| 10 ms | 97.93% |
| 16 ms | 89.36% |
| 20 ms | 73.32% |

We used the first pilot to inform the candidate list. The second calibration screened each candidate on the new machines twice in randomized order. We required the entire mean clock range to lie within 70–90% and chose the midpoint closest to 80%. Both 16 and 20 ms qualified. The 20 ms setting was closer. Screening results were excluded from training and evaluation.

Four fresh uncapped trials reached 100% and supplied 200 complete periods. The existing optimizer used receiver delays to choose publisher phases on a 5 ms grid that minimize predicted excess arrivals per validation window. Resampling training periods predicted 34.16% overflow for ordinary staggering and 0.21% for guided. Overflow forecasts and observed delivery are different endpoints. We saved the phase vector, data hashes and main trial order before the first paired run. The model was never refitted. All live runs used a 15 s warmup, 20 s measurement and 5 s drain.

## Why ordering matters

The ordinary schedule spaces publishers 25 ms apart and alternates between cities. During the main comparison, 98.20% of local deliveries arrived on time with ordinary staggering, compared with only 53.28% across cities. Guided scheduling achieved 99.78% locally and 99.94% across cities. The mean number of validation rejections per trial fell from 5,632.4 to 30.5. The pattern is consistent with distant and local messages colliding at receivers.

After inspecting early paired results, we used only the uncapped training logs to investigate publisher placement. In a replay of the 200 periods, alternating sites produced 34.11% estimated overflow, compared with a median of 18.79% across 100 random publisher orders. Assigning eight consecutive slots to each city reduced this estimate to 6.81%. Choosing the best of 0, 5, 10 and 15 ms common shifts reduced it further to 0.97%. All slots remained 25 ms apart. The follow-up used the selected 15 ms shift and ten new matched pairs. We saved its design before those pairs started. It is a post-hoc control. The design does not isolate the separate causal contributions of grouping and rotation.

The implementation called curvature_guided optimizes capacity overflow using measured arrival delays. These experiments show that the resulting schedule can improve delivery here. They do not distinguish a universal curvature law from other ways of minimizing collisions. Both comparisons used one physical site pair, one receiver setting and short runs. The overlay seed was matched, but GossipSub can build different actual meshes. A stronger confirmation would specify the grouped baseline and an independent delay-aware scheduling method in advance, then repeat on an independent site pair or additional VM placements with a frozen evaluation protocol.

## Integrity, clocks and cost

The controller verified both host identities, private routing, connected meshes, schedules, event provenance, receiver windows, file hashes and deadline counts. The first infrastructure check found missing private routes, which were added for the two peer addresses before measurements. Both workers used the same binary with the private two-address connection allowance from the previous pilot. No trial was excluded. All 41,600 publications succeeded and no trace drops occurred. The largest per-host p95 publication error was 2.270 ms, below the 3 ms limit.

Sampled combined clock estimates ranged from 1.600 to 4.346 ms across all 52 trials. Each run used 14 chrony readings per host and measured drift. No trial met the original strict 1 ms clock requirement. The exploratory analysis allowed ±8 ms for cross-host elapsed times. Same-host timing used one monotonic clock. Missing deliveries count as failures. Timing bounds change the classification of recorded arrivals and do not simulate how shifting the actual sending or validation times would change contention. No timing shifts were injected in this calibration.

DigitalOcean showed zero Droplets after cleanup. The temporary VPC connection and public key were removed, along with the local key pair. At $0.095 per worker-hour for about 46 minutes each and about 1.53 GiB private outbound at $0.01/GiB, the estimated cost is $0.16 before taxes or credits. The final invoice may differ.

## Reproduction

The private archive contains network metadata. It excludes the operator inventory and SSH credentials. From the extracted archive root using Python 3.12 and NumPy 2.5.5, run these offline commands in order.

    python cal2.py audit
    python cal2_details.py
    python cal2_sensitivity.py
    python cal2_grouped.py audit
    python cal2_view.py

The stored Linux binary is read for its hash during the audit. The results and grouped_results CSVs include all runs. The pairs_passed and grouped_pairs_passed CSVs hold the individual comparisons. The grouped manifests use the existing custom-phase scheduler for both vectors. The actual_arm field and grouped_lock.json identify which policy ran.

- Main design SHA-256 — eff907e6c0f97d7cab70ab40996e8871c689f068df9d748b47bbadbebfc8524c
- Frozen phases SHA-256 — f79ded4b5895f7e206dae17470bff3492247556a2b448f9b03d825776b9edaf9
- Follow-up design SHA-256 — 1e196f20abfee7b85334f466c42768f98b9bbdf8b55710f8d76192d392ce99d6
