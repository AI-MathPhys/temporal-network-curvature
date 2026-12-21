# GossipSub on DigitalOcean · receiver resources

**Calibration pilot.** Only F0 is exposed in the manual workflow. The 588 assignments are prospective. Final settings require actual F0 data and an independently retained plan hash.

## Decision

Start with the 12 uncapped F0 trials. Hold confirmation until the predicted resource levels separate the policies and the clock and scheduling checks work on the four workers. A 25% reduction is a hypothesis. In the earlier [capacity48 study](https://github.com/AI-MathPhys/temporal-network-curvature/tree/main/experiments/distributed_gossipsub/wan_2026/capacity48/confirmation/results), schedule A met 90% on 0/24 topologies at two slots per receiver, B on 24/24, and neither met it at one. Uncapped replay exaggerated the observed advantage. Those were different schedules on eight shared workers. They motivate testing the threshold but supply no effect estimate for these policies.

| Stage | Matched design | Trials |
|---|---|---:|
| F0 | Four graphs, staggered, synchronized and delay-aware without caps | 12 |
| T4 primary | Three static schedules × (three admission budgets + uncapped), 24 graphs | 288 |
| T6 secondary | Four schedules × three FIFO rates, same 24 graphs | 288 |
| Total | 1 pilot fleet and 3 sequential confirmation fleets, 4 machines at a time | 588 |

Each confirmation fleet has eight randomized 24-trial blocks. Each trial starts a fresh mesh on the same intended graph and placement within the block. There are 32 peers, 16 publishers, degree target 4, 50 cycles of 400 ms, 512 bytes per message, 15 s target warmup including formation, 20 s traffic and 5 s drain. Each trial supplies 800 × 31 = 24,800 eligible pairs. The unit for inference is a matched topology block, with deployment-level dependence. Do not count millions of recipient events as independent replicates.

## Cost assumptions

One regular CPU-optimized c-4 (4 dedicated vCPUs, 8 GiB) in each of SFO2, NYC1, LON1 and AMS3, connected via WireGuard over public regional routes. The [published rate](https://www.digitalocean.com/pricing/droplets) is $0.125 per VM-hour or $0.50 per fleet-hour. The approved pilot uses San Francisco, New York, London and Amsterdam. This replaces the proposed Toronto site with Amsterdam and moves both US sites within their metros. Calibration is specific to these routes. Availability is rechecked before provisioning. No automatic region or CPU substitutions.

The three successful earlier fleets took 9,505.22 seconds for 144 trials, about 66 seconds each including setup. At that rate 588 trials take 10.78 hours and cost $5.39 in compute. Plan for 11–13 billed fleet-hours ($5.50–6.50). F0 alone should take about 20–35 minutes including setup ($0.17–0.29 compute). Old egress scaled by trial count suggests 40 GiB. Allow 40–60 GiB including telemetry, or $0.40–0.60 if all exceeds [included transfer](https://docs.digitalocean.com/platform/billing/bandwidth/). These are estimates, not guaranteed charges. Allow $1 for F0 or $10 for the full campaign, including F0, subject to approval. Taxes, capacity failures, unexpected traffic and any GitHub Actions charges can change the bill. Wall time between deployments is unbilled once verified destroyed.

## What gets tested

- **T4** applies a per-peer validator limit per 20 ms window. Live rejection can change forwarding. Each static policy gets its own optimally allocated vector for the same total budget. The comparison concerns the schedule and its allocation jointly. It measures provisioned admission slots, not RAM, VM count or a cloud invoice.
- **T6** applies one serial application queue after subscription per peer, unlimited validation, 20 CRC scans per job, service time at least 1/rate. Queued and late jobs persist. Work unfinished at drain misses the deadline. This tests receiver processing downstream of routing. It does not slow GossipSub forwarding.
- Every T6 policy sends a 32-byte heartbeat per receiver on a second topic at 320 ms in each cycle. Each feedback publisher independently ranks senders using the last received backlog per receiver available 3 ms before cycle start, with zero for unknown state. The placement rule adapts the earlier idle-gap heuristic to equal jobs and 25 ms spacing. Different views can cause slot collisions. Logged reports permit independent replay of every decision. This measures real report staleness, not a controlled RTT intervention. To attribute a difference to latency, add a matched low-lag comparator in another design. Guidance trained on admissions is transferred to FIFO, not optimized for service.

## Pilot and freeze

1. Require three consecutive pairwise clock checks at or below 6.5 ms before measurement. Each trial also checks 6.5 ms before starting, the full pairwise 8 ms envelope, at most 1 ms drift, and per-worker and pooled median and p95 schedule errors at most 1 and 3 ms.
2. Run the eight staggered/synchronized trials first. Fit the independent delay-aware phases from those uncapped path medians without any capacity objective. Then run the four remaining trials. Retain the order and graph seeds. No reruns of measured trials. Stop for failed quality checks, clean up and retain partial data.
3. After verified cleanup, check all 12 trials, require conservative uncapped reach at least 90% each, and fit the capacity-one phase optimizer on F0. Compute greedy marginal counts on replayed offers with at least one slot per peer. The allocation is exact **only** for total admissions on those fixed offers. Training targets 95% of all eligible pairs. The exploratory search spans 32–96 slots and flags requirements beyond 64. Low is the guided threshold, high covers every threshold and at least 64, and mid uses the delay-aware threshold clamped to the interior. See freeze.py for edge handling.
4. Replay subscription delays with absolute arrival times and serial service across cycles. Estimate the guided 90% deadline threshold for each of the four graph blocks, average the three traces within each block, then take the empirical 90th percentile of those four thresholds rounded up to 0.1 jobs/s. After the pilot and before any confirmation outcomes, the multipliers were narrowed to 1.025 and 1.15. This resolves the transition near 40 jobs/s. The load is 40 jobs/s at a nonpublisher and 37.5 at a publisher. Near saturation, small additional work can change the result. Inspect warnings about a ceiling or insufficient separation. Pause if the grid is uninformative. The two observed warnings and the decision to proceed are retained in confirmation/review.json.
5. The pilot cannot validate capped forwarding, queue timing, or control path staleness on the WAN. If the service grid is marginal, consider a separate, explicitly labeled instrument check before confirmation. It is outside these 588 assignments. Do not silently add measurements or adjust a grid after seeing confirmation outcomes.

## Analysis contract

Count first completion within 140 ms of actual send. Missing, late and rejected pairs fail. Use 132/140/148 ms for cross-host sensitivity and 140 ms on the same host. Within each arm, one quality failure invalidates that block for all its comparisons. Incomplete blocks earn no passes. Require at least 90% timely pairs on 7/8 scheduled blocks in **each** fleet, equivalent to at least 21/24 overall and a per-fleet condition. This is 87.5% block reliability. A claim of at least 90% of blocks would need 22/24 and an amended rule before launch.

Require qualifying uncapped controls for T4. Report lowest *tested* qualifying resources. Compare the conservative guided threshold against each optimistic baseline threshold, requiring a tested passing high level for each. A robust saving of at least 25% against both is the primary target. Unbracketed thresholds remain undetermined. Inspect for nonmonotonicity. A coarse grid does not identify a continuous optimum. Report per-fleet outcomes and descriptive 95% intervals from 4,000 paired within-fleet block resamples. Only three independent deployments are planned.

## Operator notes

Prepared from the existing capacity48 worker, controller and fleet API, digitalocean/model.py and transfer60-asia/study/core/model.py. The relevant GossipSub code was unchanged through public main 46b8c9d. The API lifecycle replaces the proposed Terraform workspaces. No previous study files are modified.

Use Python 3.12 with NumPy 2.5.1 and Go 1.27.5. Run inside this folder. The following local steps do not provision anything.

```sh
mkdir -p build
python -m unittest -v
python protocol.py prepare runs/design
CGO_ENABLED=0 go -C worker build -mod=readonly -buildvcs=false -trimpath -o ../build/wan-local ./cmd/wan
python protocol.py smoke build/wan-local runs/smoke
GOOS=linux GOARCH=amd64 CGO_ENABLED=0 go -C worker build -mod=readonly -buildvcs=false -trimpath -o ../build/wan ./cmd/wan
sha256sum build/wan
```

The pilot and cleanup workflows are installed under .github/workflows. Configure a temporary restricted TNC_RS_F0_DO_TOKEN repository secret for account, region/size, Droplet and SSH key operations and the TNC_RS_F0_PUBLIC_CERT public recipient certificate variable. Keep its private key offline. Verify that the encrypted artifact can be decrypted before renting. The default CHECK reads capacity and price. RUN-F0 explicitly rents the calibration fleet only. The provisioning routine verifies instance metadata, pins SSH host keys, allows SSH from the runner and limits WireGuard to the assigned machines. Cleanup runs in a finally block, a follow-up step and an independent workflow. Verify deletion of all four machines and the ephemeral key. Revoke temporary access after verification. Guards are estimates, not provider-enforced caps.

## Frozen confirmation

The [pilot](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50734741893) passed all 12 trials. Of 297,600 possible recipient deliveries, 297,352 met the deadline. This uncapped calibration cannot establish any resource advantage. The provisional replay predicts 35, 43 and 64 slots for guided, delay-aware and staggered schedules, respectively. A 25% saving against both remains the target despite the smaller predicted saving against delay-aware. At 40 jobs/s only eight of the twelve staggered traces passed on replay. This motivated the tighter FIFO grid of 40, 41 and 46 jobs/s before live confirmation.

See [the recorded review](confirmation/review.json) and [the full assignment lock](confirmation/plan.json). Trial order, 576 assignments and all qualification rules are preserved. At most two extra connection attempts are allowed only before a start manifest exists. A second setup attempt cannot follow a measured trial. Per-fleet guard limits are five hours and a $4 forecast before tax. A separate hosted job checks deletion of run-specific machines and keys before the next fleet can begin. No account credentials are included in the scientific archives.

After decryption, pair each live directory with its matching cleanup.json. Run `python audit.py confirmation/plan.json EXPECTED_SHA F1 F2 F3 runs/analysis`. Incomplete deployments require separate accounting. The analyzer refuses missing directories, repeated deployments and inconsistent provenance.

Linux amd64 SHA-256 · `f759426af2ff30e0c22ceb5350eb103458ce1145652b932a08427e5cca290aa7`

Prospective assignments SHA-256 · `516d2ae247a99e24a8cb51564ee03401ecad82972cea448aa82cfdf39184daa5`

The local smoke block uses artificial stress phases, budgets and rates. Feedback timing and congestion observed locally are engineering diagnostics only. All loopback results are marked ineligible for scientific analysis.
