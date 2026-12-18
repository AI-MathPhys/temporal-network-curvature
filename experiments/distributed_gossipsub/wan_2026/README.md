# Timing and delivery over wide-area GossipSub

**December 2026 · DigitalOcean field measurements** · [All field experiments](../../../docs/field-experiments.md) · [Shared-worker report](r8work-261213/results/README.md) · [Dedicated-worker report](transfer60-asia/verified/Report.md)

**Capacity crossover** · [48 live trials and raw measurements](capacity48/results/README.md). A led by 3.58 percentage points at capacity one. B led by 7.54 points at capacity two. Both reached 100% without a cap. The [144-trial confirmation](capacity48/confirmation/results/README.md) found mean gains of 3.35 and 6.81 points in the same directions across three new fleets.

## What we tested

Can a publisher change when it sends a message and improve the fraction of recipients reached by a deadline? Each comparison holds the offered workload and intended overlay topology fixed. Libp2p GossipSub forms the actual mesh, so the routes can vary between trials. The test imposes a local admission limit at each receiver. Two messages that arrive in the same window can compete even if their send times differ. A schedule that spreads departures evenly can therefore leave arrivals clustered.

For the principal eight-worker comparisons, 16 publishers each send 50 messages of 512 bytes every 400 ms over 20 seconds, following warmup. Aggregate load is 40 messages per second. Each of 128 peers is eligible to receive every publication except its own. The outcome is the share of **101,600 possible deliveries** first received within 140 ms of the send attempt. Missing messages score zero. Under the main capacity setting, a receiver admits one message per fixed 20 ms window.

- **Ordinary** spaces publishers evenly in numerical order.
- **Grouped** uses the training data to choose a regional ordering and rotation of an evenly spaced schedule.
- **Delay-aware** uses predicted median delays to spread arrivals around the period without using the window boundaries.
- **Guided** uses sampled training periods to choose phases that minimize predicted overflow at the admission limit. The code calls this policy `curvature_guided`.

Training precedes the held-out comparisons. Paired effects use the topology block as the unit of analysis. A gain of 7 percentage points corresponds to roughly 7,100 additional timely recipient deliveries per trial at 128 peers. It does not imply a 7% increase in the number of publications.

## From calibration to replication

| Stage | Evidence and interpretation |
|---|---|
| [Clock diagnostic](do-diagnostic-261212/REPORT.md) | Seven diagnostic runs. The original 1 ms uncertainty gate failed. None qualified for training. |
| [Timing pilot](do-pilot-261213/REPORT.md) | 57 completed runs. Ordinary staggering delivered 99.89% at the nominal 32-peer setting with two admissions per 50 ms. The ceiling left little room to compare optimizers. |
| [Second calibration](do-cal2-261213/REPORT.md) | 52 trials. A separate screen selected one admission per 20 ms. Guided beat ordinary by 24.853 points and grouped by 1.474 points in two distinct sets of ten pairs. Both are exploratory. |
| [Shared CPU](r8work-261213/results/README.md) | 809 assignments. Of 797 eligible trials, 721 formed 103 complete seven-policy blocks. Nine blocks supported the primary comparison. |
| [Dedicated CPU](transfer60-asia/verified/Report.md) | 252 planned orders. 247 passed quality checks, including 12 setup or training trials and seven valid trials in excluded blocks. The analysis uses 228 trials in 57 four-policy blocks across three deployments. |

The first three stages used San Francisco and New York. The shared study added Toronto and London. The dedicated study used Singapore in place of Toronto, with two workers in each region. Both eight-worker studies used WireGuard. The dedicated study also changed the machines and schedule training. The change in effect size cannot be assigned to a single cause.

### Timely delivery at 128 peers and capacity one

| Deployment | Complete blocks | Ordinary | Grouped | Delay-aware | Guided | Guided minus delay-aware |
|---|---:|---:|---:|---:|---:|---:|
| Shared | 9 | 78.67% | 91.72% | 92.35% | 94.15% | +1.80 pp |
| Dedicated A | 16 | 77.42% | 79.28% | 80.63% | 87.66% | +7.03 pp |
| Dedicated B | 25 | 77.00% | 81.20% | 81.14% | 89.07% | +7.93 pp |
| Dedicated C | 16 | 77.38% | 80.92% | 81.87% | 89.65% | +7.78 pp |

The shared-worker gain over ordinary staggering was 15.48 points (Holm-adjusted p = 0.0117). Against grouped and delay-aware scheduling the adjusted p-values were both 0.1094. After trial 6, CPU contention led to an amendment retaining pooled timing checks and flagging individual worker misses. Only two primary blocks passed the original stricter rule. See the [amendment](r8work-261213/results/amendment.json), [trial ledger](r8work-261213/results/trials.csv) and [paired tests](r8work-261213/results/comparisons.csv).

The dedicated experiment froze all four schedules on A and retained them on replacement workers B and C. Interruptions at orders 80, 183 and 250 excluded three whole blocks. Orders 251 and 252 never started. Each deployment favored guided scheduling over all three controls after Holm adjustment of the three two-sided paired sign-flip tests within that deployment. Guided beat delay-aware in 15/16, 25/25 and 15/16 blocks. All three gains stayed positive under the ±8 ms clock sensitivity calculation. The [comparison table](transfer60-asia/verified/comparisons.csv) includes marginal bootstrap intervals. The [route table](transfer60-asia/verified/routes.csv) separates deadline misses from eventual delivery.

The evidence supports optimizing admission-window occupancy under this workload. It cannot distinguish a general curvature law from the benefits of collision avoidance. Shared training, complete-block selection and the unplanned deployment split limit generalization. There is no pooled 60-block test. At lighter contention the schedules can approach the same ceiling.

## Reproduce the tables offline

From the repository root, using Python 3.12, run

```sh
python experiments/distributed_gossipsub/wan_2026/verify_results.py
```

This standard-library check verifies the two-site counts and contrasts, both eight-worker result manifests, the primary paired tests, frozen analysis sources, and all 40 Robotarium script and simulator report digests. It requires no account or VM. The [individual orders](transfer60-asia/verified/trials-audit.csv) include failures and the [worker hashes](transfer60-asia/verified/hashes.csv) identify the underlying evidence.

## Source map

### Raw data

The [December measurement release](https://github.com/AI-MathPhys/temporal-network-curvature/releases/tag/wan-data-2026-12) includes all 8,688 compressed worker event streams, including partial or excluded measurements where they exist. The bundles omit credentials, SSH inventories and public worker addresses. Historical reports describe the original private working directories. This release contains the checked measurement files.

| Download | Compressed worker logs | Contents |
|---|---:|---|
| [Two-site ZIP](https://github.com/AI-MathPhys/temporal-network-curvature/releases/download/wan-data-2026-12/two-site.zip) | 232 | Clock diagnostics, timing pilot and second calibration |
| [Shared ZIP](https://github.com/AI-MathPhys/temporal-network-curvature/releases/download/wan-data-2026-12/shared-809.zip) | 6,464 | Eight-worker study including incomplete blocks |
| [Dedicated ZIP](https://github.com/AI-MathPhys/temporal-network-curvature/releases/download/wan-data-2026-12/dedicated-252.zip) | 1,992 | Fleets A, B and C under `live`, `fleetB` and `fleetC` |

The [per-trial summaries](summaries/) contain 116 two-site, 805 shared-worker and 247 dedicated-worker records. Each JSON line preserves the source path, original summary digest and metrics. These include diagnostics and timing misses where a summary exists. Use the eligibility columns in the trial tables to identify the analysis sample. For the dedicated trials, the summary includes delivery counts by ordered regional pair. [Extraction code](extract_summaries.py) rebuilds these files from the original measurement bundles.

The [archive inventory](archives.json) records the byte sizes, file counts and SHA-256 digests of the three underlying measurement bundles. If you have the bundles, pass their containing directory as the optional argument to `verify_results.py`. The result tables and primary checks above work without the bundles.

### Controllers and analysis

- The parent [DigitalOcean controller](../digitalocean/) and [Go worker](../peer/cmd/wan/) implement the two-site testbed. The `pilot_*`, `shift_*` and `cal2*` scripts here record the successive designs. For their original import layout set `PYTHONPATH` to the repository root. They were originally run alongside a checkout named `source`.
- [Shared measurement controller](r8work-261213/shared_study.py), [quality rule](r8work-261213/shared_rule.py), [audit](r8work-261213/audit.py), [Go source](robust8/peer/) and [executed design](r8work-261213/proposed/).
- [Dedicated design](transfer60-asia/study/plan/), [controller](transfer60-asia/study/study.py), [Go source](transfer60-asia/study/peer/), [reconciliation](transfer60-asia/fleetB/reconcile.py) and [trial verification](transfer60-asia/verified/verify.py).
- `do-plans`, `robust8`, `confirm60`, `confirm60-transfer` and the original [Singapore preparation note](transfer60-asia/README.md) document preparation and alternatives. Their plan counts and rehearsal outputs are excluded from the result counts. The dated reports above describe execution.
- Live drivers are historical research code. They assume the original Windows workspace, external binaries, account permissions and temporary machine inventories. Some can rent or remove cloud resources. Use the offline check above for result verification. Credentials, SSH inventories, local environments and compiled workers are omitted. Historical preparation manifests can reference these external binaries.
