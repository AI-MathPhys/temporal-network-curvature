# Field experiments in temporal network curvature

The question across these studies is when a limited number of contacts is better spent reaching new recipients or revisiting the same ones. Each test changes one aspect of timing or allocation under a fixed budget. A delivery, a confident robot arrival and a delivery per joule are different outcomes. Interpret each against its own controls.

| Platform | Intervention | Primary evidence |
|---|---|---|
| [FIT IoT-LAB](../experiments/physical_wireless/) | Phase offsets and recipient selection on Grenoble M3 boards | [Live trial tables, prediction locks and energy measurements](../experiments/physical_wireless/results_hardware/) |
| [Robotarium](../experiments/physical_robotarium/physical_runs/2026-12-10_protocol_1_3/) | Concentrate or distribute 12 cues during the same planned movement | [Submitted scripts](../experiments/physical_robotarium/physical_runs/2026-12-10_protocol_1_3/scripts/), [simulator records](../experiments/physical_robotarium/physical_runs/2026-12-10_protocol_1_3/simulation_validation/), [physical returns](../experiments/physical_robotarium/physical_runs/2026-12-10_protocol_1_3/returned/) |
| [Robotarium capacity study](../experiments/physical_robotarium/physical_runs/2026-12-17_capacity_B1/) | Vary recipient capacity under two allocations of 12 task offers | [40 submissions](../experiments/physical_robotarium/physical_runs/2026-12-17_capacity_B1/submissions.csv) and [simulator results](../experiments/physical_robotarium/physical_runs/2026-12-17_capacity_B1/summary.json) |
| [Wide-area GossipSub](../experiments/distributed_gossipsub/wan_2026/) | Choose publication phases under a receiver admission limit | [809 shared-worker assignments](../experiments/distributed_gossipsub/wan_2026/r8work-261213/results/) and [252 dedicated-worker assignments](../experiments/distributed_gossipsub/wan_2026/transfer60-asia/verified/) |
| [GossipSub capacity crossover](../experiments/distributed_gossipsub/wan_2026/capacity48/) | Test whether raising receiver capacity reverses the preferred schedule | [48 pilot trials](../experiments/distributed_gossipsub/wan_2026/capacity48/results/) and [144 confirmation trials with raw measurements](../experiments/distributed_gossipsub/wan_2026/capacity48/confirmation/results/) |

## Wireless delivery and energy

On the radio testbed, staggering can reduce competition for the same channel. In experiment A the 108 hardware trials provided 36 matched comparisons. Staggering raised delivery by 24.14 percentage points on average over synchronization and yielded 14.64 additional deliveries per joule. In quiet conditions (B1) the guided schedule produced 18.26 unique deliveries/J, close to the strength-calibrated round robin at 18.20 (p = 0.345). Under burst interference (B2) it achieved 5.42 deliveries/J versus 4.45 for ordinary round robin. The [hardware summary](../experiments/physical_wireless/results_hardware/wireless_hardware_summary.json) and [protocol](../experiments/physical_wireless/README.md) separate these tests from the two-hop extension and emulator.

For new data, map hardware IDs to dense zero-based matrix indices before calling the [radio CSV parser](../experiments/physical_wireless/characterize_links.py). The [offline readiness check](../experiments/physical_wireless/audit_checks.py) demonstrates the indexing error with hardware IDs 21 and 23 in a 16-node array. The bundled link-characterization fixture is simulated. The hardware results above come from the separate live trial files.

## Robotarium and the value of repeat contacts

The same eight robots execute a six-tour schedule. A persistent allocation gives six cues each to two recipients. Rotation gives two cues each to six recipients. A single reliable cue can make broad coverage valuable. If confidence requires three observations, rotation leaves every recipient below threshold by design.

Across ten held-out simulator seeds, rotation changed the fraction arriving confidently by +30 percentage points with single cues and −25 points with uncertain evidence. The 80 calibration and 40 held-out simulator trials are separate from the physical submissions. All 40 [hardware trials](../experiments/physical_robotarium/physical_runs/2026-12-10_protocol_1_3/hardware_40/) completed. The corresponding hardware effects were +30.0 and −23.3 percentage points. Their difference was +53.3 points (95% paired bootstrap interval 46.7 to 60.0).

The [40-run video analysis](../experiments/physical_robotarium/physical_runs/2026-12-10_protocol_1_3/trajectory_reconstruction/cohort/) matched 1,520 logged proximity episodes within one nominal second under the estimated time alignment. PS 910010 ends after the cue tours and requires approximate registration from the starting layout. The other 39 recordings show the navigation deadline. Median endpoint discrepancy was 7.3 mm. Video geometry combined with logged confidence reproduced 233 of 234 arrival decisions. Full-path accuracy remains unknown. Earlier calibration attempts are kept under [protocol development](../experiments/physical_robotarium/protocol_development/).

The [capacity study](../experiments/physical_robotarium/physical_runs/2026-12-17_capacity_B1/) keeps 12 offers and varies the number of tasks each recipient may accept. In each simulated block, schedule A led 6 to 5 at capacity one and schedule B led 10 to 8 at capacity two. The archive records 40 physical submissions on 17 December 2026. It contains no hardware outcomes for this second study.

## GossipSub and the value of staggering

[Download the raw worker logs](https://github.com/AI-MathPhys/temporal-network-curvature/releases/tag/wan-data-2026-12) · [Browse trial summaries](../experiments/distributed_gossipsub/wan_2026/summaries/) · [Verify the files offline](../experiments/distributed_gossipsub/wan_2026/README.md#reproduce-the-tables-offline)

Receiver limits make arrivals in the same window compete. The guided schedule fits measured delays to reduce predicted overflow. At 128 peers and one admission per 20 ms, the guided schedule beat ordinary staggering by 15.48 percentage points in the shared-worker study. Comparisons against grouped and independently delay-aware schedules were inconclusive after correction.

The dedicated-worker study held the trained schedules fixed across three deployments. The mean advantage over delay-aware scheduling was +7.03, +7.93 and +7.78 points. The same direction held against both staggering controls. Interruptions left 57 complete matched blocks of 60. Report these by deployment because splitting the run changed its design. The [methods and results](../experiments/distributed_gossipsub/wan_2026/README.md) include the two-site diagnostics, calibration, timing amendments, excluded assignments, uncertainty estimates and offline verification command.

These live wide-area trials used DigitalOcean. [FABRIC preparation](../experiments/distributed_gossipsub/LIVE_SETUP.md) and the [local TCP benchmark](../experiments/distributed_gossipsub/README.md) are distinct. Evidence for a useful policy under these conditions does not establish a universal quantitative law across platforms.
