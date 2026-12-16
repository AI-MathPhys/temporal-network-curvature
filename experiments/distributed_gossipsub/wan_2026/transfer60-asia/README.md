# GossipSub geographic transfer study

**Prepared 14 December 2026 • 60 matched networks • no cloud execution**

[Protocol](study/plan/protocol.json) · [Trial order](study/plan/trials.csv) · [Cost model](study/plan/budget.json) · [Design hashes](study/plan/design.json) · [Short local checks](study/rehearsal.json)

## Research question

After fitting fresh schedules on a small network, does the curvature-guided scheduler improve 140 ms delivery at 128 peers across three continents, relative to each of three alternatives? This tests transfer of the scheduling method with recalibration. It does not test a fixed phase vector learned in the earlier deployment.

Keep the 809-trial shared-CPU study separate as exploratory evidence. This campaign changes both CPU tenancy and geography. A difference between studies cannot identify the effect of either change in isolation. The 60 randomized networks share a deployment and calibration. Each network contributes one observation per comparison. Results apply to these routes, workload and policies.

## Field design

Two identical DigitalOcean c-4 machines at each of San Francisco SFO2, New York NYC1, Singapore SGP1 and London LON1, in that slot order twice. Each has four dedicated vCPUs and 8 GiB. Peer i runs on slot i modulo eight. The private WireGuard overlay uses 28 links, a 1380-byte MTU and no artificial delays. Require all sites together. No site substitutions, mixed machine types, or partial fleets kept while waiting.

| Stage | Runs | Purpose |
|---|---:|---|
| F0 | 3 | Check clocks, mesh, traffic and publication timing at 128 peers with ordinary staggering and capacity one. |
| F1 | 9 | At 32 peers collect three uncapped runs each of regular, synchronized and staggered traffic. Fit once on 450 fresh periods. |
| F4 | 240 | At 128 peers, run all four scheduling policies in independently randomized order on each of 60 matched topologies. |

Each trial schedules 16 publishers × 50 messages × 512 bytes over 20 seconds, with 15 seconds of warmup and 5 seconds of drain. The period is 400 ms and the aggregate load is 40 messages/s. Each receiver admits one message per fixed 20 ms window in F0 and F4. Every comparison shares the intended graph within a block. Actual overlay meshes may evolve differently. The plan reuses the seeds reserved for the unexecuted four-region design. Never pool both variants or count them as independent campaigns.

Freeze the four phase vectors and archive their hash before the first F4 run. Ordinary staggering uses 25 ms gaps in numerical publisher order. Grouped staggering selects a regional ordering and rotation from training overflow. The separate delay-aware competitor spreads median predicted arrivals around the cycle without using admission-window boundaries. The guided policy minimizes predicted overflow using sampled training periods. No old hardware observations or synthetic test data enter a live fit.

## Endpoints and decision rule

The primary measure is the share of all 800 × 127 = 101,600 eligible sender-to-recipient deliveries per F4 trial first received within 140 ms of the send attempt. Count missing deliveries as failures. Preserve this deadline even if distant paths are slow. Compute the guided minus control difference in each complete block. Report average percentage-point gain, wins, ties, exact two-sided paired sign-flip tests on integer counts, and Holm-adjusted p-values across all three controls. A superiority claim for a control requires a positive mean and adjusted p ≤ 0.05. A claim across all controls requires all three tests to pass.

The 95% percentile intervals use 10,000 resamples of whole matched blocks with seed 60121427. These intervals are marginal, without multiplicity adjustment. Report a separate clock sensitivity range by shifting cross-worker delays by ±8 ms. Timing bounds describe clock uncertainty only.

### Separating late arrival from missing delivery

Read the 16 ordered source/destination region pairs, including within-region pairs, from the first-delivery logs. These refer to endpoints, not individual routing hops. There are 6,400 opportunities in each off-diagonal pair and 6,200 in each within-region pair. Six Singapore cross-region directions account for 38,400 opportunities (37.8%). The other 63,200 include Singapore-local deliveries. For the same complete blocks, report each schedule's reach by 140 ms, by 200 ms and by the end of observed traffic. Retain every opportunity in each denominator. These secondary summaries describe sensitivity to longer routes and cannot rescue a failed primary test. No deadline selection, regional exclusions or recalibration after viewing outcomes.

## Quality, cost and stopping

Require a connected mesh, all 800 sends, 100 per worker, no failed sends, trace loss or invalid timestamps, median absolute schedule error ≤1 ms and p95 ≤3 ms on every host and pooled. Require the worst pair clock bound ≤8 ms and drift ≤1 ms on each host. Require all F0 and F1 runs to pass. Preserve every measured attempt. Exclude all four members from the primary analysis if any F4 member fails quality. List failed arms, analyze only complete strict blocks, and report possible selection effects. Stop for infrastructure or integrity failure and retain the partial data. Only failures before a start manifest may be retried. No measured replacements or stopping for an observed effect.

At $0.125 per worker-hour, the eight workers cost $1/hour. The estimated 4.25–5.55 h includes setup and cleanup. Using prior traffic increments yields 88–133 GiB, or $5.13–$6.88 including transfer before tax if all outbound bytes are charged. The Singapore deployment may differ. The local guard stops at a projected $7.50 before tax or 6.25 h to preserve room under $10. This is a local guard, not a provider billing limit. Keep the controller online through cleanup.

## Verification and operations

This is a local preparation record. It has not been externally registered. Preserve the protocol and hashes before observing outcomes. The machine-readable plan and trial order take precedence over narrative summaries.

- From study, use Python 3.12 with the pinned NumPy version and pytest. Run "python -m pytest -q" and "python rehearse.py". The short cases use local processes and synthetic training delays. They cannot establish wide-area performance or clock quality.
- From ops, run "python -m pytest -q" and "python launch.py validate" for local checks. The capacity check uses the isolated study context. The Windows launcher expects the existing doctl installation at the sibling r8work-261213/cli location under fabric-live-setup. No credentials are included. Keep original and alternative launchers mutually exclusive.
- Live provisioning is a separate decision. After authorization the launcher rechecks the available sites and price, arms cleanup, provisions eight machines with a temporary key, checks boot proofs and overlay links, and runs the fixed plan under supervision. Verify teardown and removal of the temporary key. Use revoke60.py to revoke the study access, then results60.py to replay the complete logs and write results.json. Do not publish without authorization.
