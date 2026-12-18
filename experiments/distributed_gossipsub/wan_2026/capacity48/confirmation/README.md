# Independent confirmation of the GossipSub capacity crossover

**Completed 17 December 2026.** See the [144-trial report, figure and raw measurements](results/README.md). The [original prospective protocol](https://github.com/AI-MathPhys/temporal-network-curvature/tree/738487de6ecf0ae2c900c52272332943bc980564/experiments/distributed_gossipsub/wan_2026/capacity48/confirmation) precedes the startup notes below.

The [48-run pilot](../results/README.md) selected the hypothesis. None of those observations enter this test. The [assignment file](plan.json) and [canonical SHA-256](plan.sha256) fix the study before allocation.

## Question and design

Does the same pair of publisher schedules switch rank when local receiver capacity doubles? In the pilot, A led B by 3.58 percentage points at capacity one and B led A by 7.54 points at capacity two. The between-topology sample standard deviations of the paired differences were 2.31 and 1.48 points. The smaller advantage was as low as 0.43 points. Both signs matter, and one deployment gives little information about changes across machines.

Use **three fresh deployments of eight workers**, one fleet at a time. Run F1, F2 and F3 in distinct sessions, preferably at different times of day. Fix their windows before inspecting any confirmation outcomes. Each fleet supplies eight new topology blocks, for **24 blocks and 144 trials**. Each block runs A and B under capacity one, two and unlimited in a seeded random order. This gives 96 capped trials and 48 controls. Seeds 144121701 through 144121724 define fresh intended graphs. Mesh formation remains live. Keep the [pilot phases](../phases.json), peer placement, message workload and timing rules fixed. The schedule seeds are identifiers only. No phase optimization or new calibration takes place.

Each trial uses 32 peers, 16 publishers, 800 messages of 512 bytes, a 400 ms period, 20 ms admission windows and a 140 ms receipt deadline. Count the first receipt per non-origin peer and message. The denominator is 24,800 per trial. The planned total is 115,200 publications and 3,571,200 potential recipient deliveries. The inferential unit is a matched topology block.

## Decision fixed before launch

1. Apply the [pilot eligibility criteria](../analysis.py) without reference to delivery outcomes. Require all six trials for a complete block. Keep the per-host timing rule as a separate whole-block sensitivity analysis. With fewer than seven complete blocks on any fleet the study is insufficient.
2. Count a joint win only when A minus B at one and B minus A at two are **both strictly positive on the same topology**. Ties and ineligible blocks cannot earn wins. Keep the denominator fixed at 24. For a one-sided exact binomial test of a joint-win probability at most one half, require **at least 17 of 24** (tail probability 0.03196 at the boundary). The claim concerns how often both directions hold. It does not establish a three-point minimum gain.
3. Additionally require both mean gains to be positive separately on every fleet and both pooled conservative mean contrasts to remain positive under the pilot's ±8 ms cross-worker deadline sensitivity. Require the absolute pooled mean unlimited A minus B gap to be at most 1 percentage point. This new control tolerance is a diagnostic safeguard. It does not prove equivalence.
4. Publish all paired effects, eligibility failures, fleet means, strict results, unlimited gaps and shadow contrasts. Means weight each complete block equally. No retuning, replacement, optional stopping for success, or combining with the pilot. If an assignment is interrupted or the logs are incomplete, preserve the partial data and stop for review. The final tool requires three complete, auditable session archives even when individual trials fail quality checks.

The exact tail assumes independent blocks conditional on the tested environments, with joint win probability at most 0.5 per block under the null. At an illustrative true joint win probability of 0.80 the count threshold alone has a 91.1% chance of passing. At 0.75 this falls to 76.6%. Additional gates can reduce success further. These are scenarios, not estimates from eight pilot wins. Shared fleet conditions can correlate blocks. Report the three sessions separately and limit conclusions to these routes and conditions. Three fleets cannot establish a population-wide rate across clouds or isolate the cause of the reversal.

## Cost and operations

Use two standard shared 4-vCPU, 8 GiB Droplets in each of SFO2, NYC1, TOR1 and LON1 over the same private WireGuard mesh. At the [DigitalOcean rate](https://www.digitalocean.com/pricing/droplets) of $0.07143 per machine-hour the fleet rate is $0.57144 per hour. The successful pilot occupied roughly 49 minutes of billable time and sent 3.24 GiB. Three similar sessions would cost about $1.50 before tax even charging all traffic at the [overage rate](https://docs.digitalocean.com/platform/billing/bandwidth/). Allow 50–75 minutes per session, or roughly $1.53–$2.24 in total including that transfer estimate. This excludes unusual provider delays, retries and any separately billed CI. A suggested $9 total ceiling reserves $3 per dispatch. Recheck actual spend and outstanding charges before each fleet. Provider restrictions or cleanup failures can exceed software guards.

## Reproduction and execution

Run these commands in the parent capacity48 directory. The first two work offline. The optional smoke command requires the local worker built as in the [pilot instructions](../README.md) and uses loopback only. Its batch argument selects the design.

```sh
python confirm.py verify
python -m unittest -q
python confirm.py smoke RUN-F1-USD3 runs/new-local-smoke
```

The [manual workflow](../../../../../.github/workflows/capacity48.yml) defaults to CHECK. No push schedules a rental. Before any paid dispatch obtain authorization, install temporary credentials and verify the encryption recipient, capacity, available budget and [cleanup workflow](../../../../../.github/workflows/capacity48-cleanup.yml). Follow the [pilot operations guide](../README.md). Use the confirmation options in order, one per session. The historical 48 option is the pilot. Keep the same main commit and worker binary throughout. The sequence check refuses repeat dispatches, even after a failed startup, and requires the previous session to have succeeded. Review any interruption manually. Verify deletion and recover encrypted data between sessions. Remove temporary access and revoke the provider token after cleanup.

For the final analysis supply the three decrypted live directories in order and a new output filename. The analyzer checks the plan locks, separate deployment identifiers, cleanup receipts, chronology, commit, binary hashes and raw observations.

```sh
python confirm.py analyze F1/live F2/live F3/live confirmation-report.json
```

## Startup review before the first publication

[First setup](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50205734473) stopped during the first mesh exchange. Two TCP dials timed out. The recovered directory contained eight stderr files, no start manifest and no measurements. The controller writes a manifest before releasing a schedule. The [fallback cleanup](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50207177848) also succeeded. This setup cost approximately $0.075 and counts against the overall study budget.

After manual review, only that exact failed setup is exempted from the dispatch history guard. The controller now exercises all directed tunnels after the clock screen. If a dial times out before a start manifest exists and the directory contains only the eight stderr files, preserve them and allow one further connection setup for that assignment, at most three per fleet. All measurements still use the same worker source, phases, graphs, order, timing rules and decision. No measured or started trial can be retried. Report any such additional setups with the results.

## Review after F1 and before any F2 measurement

[First F2 setup](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50215359439) failed at the remote boot readiness check. The recovered archive contained only the study lock and the cleanup receipt. [Fallback cleanup](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50215971131) also succeeded. Approximately $0.027 counts against the study budget. No delivery comparisons were reviewed.

Only this exact failed setup is additionally exempted. The workflow dispatcher now explicitly checks out the [F1 source commit](https://github.com/AI-MathPhys/temporal-network-curvature/commit/c931774a6dfd01d81c62a8e38a279df27038a794) after the sequence gate and verifies the F1 worker SHA-256 before renting. The controller receives the checked-out source SHA for the study lock. The separate dispatch commit, study commit and run ID are recorded in dispatch.txt and in the workflow logs. F1 remains the sole eligible first deployment. This separates the revision of the dispatch checks from the fixed revision of the actual experiment.

## Review after F2 and before any F3 measurement

[First F3 setup](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50225179580) stopped at the CPU screen. The largest worker p95 values were 11.46, 7.43 and 6.29 ms against a 5 ms threshold. No trial started. The primary and [fallback cleanup](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50225971577) succeeded. Estimated setup cost was $0.039. This dispatch-only amendment records that exact setup as ineligible and recognizes the successful F2 dispatch. The pinned source, binary and all gates remain fixed. No delivery comparisons were inspected.

[Additional F3 startup](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50227639864) was also reviewed and excluded before publication. Worst-worker p95 was 6.07, 6.70 and 5.88 ms. Estimated setup cost was $0.039. The cleanup receipt confirmed removal. Only this additional exact failed setup is exempt. The study revision and all thresholds remain unchanged.

[Additional F3 startup](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50228742058) was also reviewed and excluded before publication. Peak p95 delays were 5.30, 6.19 and 5.77 ms. Estimated cost was $0.041. The cleanup receipt confirmed removal. Only this additional exact failed setup is exempt. The study revision and all thresholds remain unchanged.
