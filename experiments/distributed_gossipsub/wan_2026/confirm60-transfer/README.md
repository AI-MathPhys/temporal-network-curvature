# Optional geographical transfer study • 60 matched networks

This alternative changes the geographical routes and cannot replicate the original geography. Prepared locally on 14 December 2026. No allocation, registration or WAN execution is included. The plan is independent of the prior shared-CPU data. [Trial order](plan/trials.csv) · [Protocol](plan/protocol.json) · [Checksums](plan/SHA256.json) · [Cost assumptions](plan/budget.json)

## Design

The question is whether curvature-guided scheduling improves the fraction of timely deliveries versus ordinary staggering, region-grouped staggering and the independently optimized delay-aware policy. Only the capacity-one regime at 128 peers is tested for confirmation. The three comparisons form one family. Each matched network supplies one paired difference per comparison.

Use eight identical dedicated machines, two each in SFO2, NYC1, SGP1 and LON1, in that order twice. Keep the prior 28-link WireGuard overlay and 1380-byte MTU. This preserves the transport design across campaigns. Actual routes and realized meshes can vary. The 60 topology seeds are new. These are 60 topology repetitions on one deployment with one fitted set of schedules. They do not establish transfer across independent providers or calibration campaigns.

| Stage | Trials | Purpose |
|---|---:|---|
| F0 | 3 | Check 128 peers at capacity one with ordinary staggering under the intended load |
| F1 | 9 | Fit from fresh uncapped data at 32 peers, using three replicates each of regular, synchronized and staggered schedules |
| F4 | 240 | 60 new networks × four schedules in seeded randomized order within each network |

F1 retains the nine training runs used in the previous design and omits its unused diagnostic cells. Fit once on 450 periods. Freeze all vectors and record the hash before F4. The ordinary schedule spaces senders 25 ms apart, grouped staggering optimizes the order and rotation of regions, delay-aware scheduling spreads predicted arrivals using median delays without window information, and guided scheduling minimizes estimated overflow. Each trial uses 16 publishers, 50 messages each, 512 bytes per message, 400 ms period, 15 s warmup, 20 s measurement and 5 s drain. A receiver admits one message per fixed 20 ms window.

## Analysis and stopping rules

For every F4 trial, count deliveries to other peers within 140 ms of the send attempt and divide by 800 × 127 = 101,600. Missing deliveries count as failures. Report percentage point gains, wins, ties, and exact two-sided paired sign-flip tests on integer counts. The implementation computes the tail with subset sums. Apply Holm correction across all three comparisons at familywise 0.05. Claim an advantage over a given comparator only for a positive mean and adjusted p ≤ 0.05. Report clock sensitivity using ±8 ms for cross-worker deliveries. These are timing bounds, not confidence intervals.

Require all eight hosts and the pooled sample to meet median absolute publication error ≤1 ms and p95 ≤3 ms, pairwise clock bound ≤8 ms, maximum drift ≤1 ms, 100 sends per worker, no failed sends, no trace drops and a connected mesh. Stop on failed F0/F1, missing data or integrity errors. For a recorded F4 quality failure preserve all data, complete the fixed assignments if infrastructure remains healthy, and exclude the entire affected block from primary comparisons. Report all exclusions and treat timing-related selection as a limitation. There are 60 assigned blocks. Do not replace measured trials, change timing rules, inspect results to decide whether to continue or silently switch hardware. Incomplete campaigns require separate review. No minimum effect is guaranteed.

## Cost planning

[Droplet pricing](https://www.digitalocean.com/pricing/droplets) and [bandwidth rules](https://docs.digitalocean.com/platform/billing/bandwidth/) checked 14 December 2026. Regional catalog listings do not guarantee stock or team access. At 50 s per trial plus 45 min for setup, fitting and teardown, allow 4.25 h. A buffered scenario uses 65 s and 60 min, or 5.55 h. The prior 128-peer capacity-one stage had median spacing of 49.76 s and a median outbound increment of 0.361 GiB. The model projects 88–133 GiB across all workers, below the 253–330 GiB accrued allowance if unused elsewhere.

| Eight matching machines | Fleet per hour | Typical compute | Buffered compute | Buffered with all outbound billed |
|---|---:|---:|---:|---:|
| Regular CPU-Optimized, 4 vCPU, 8 GiB | $1.00 | $4.25 | $5.55 | $6.88 |
| Regular General Purpose, 4 vCPU, 16 GiB | $1.50 | $6.38 | $8.33 | $9.65 |

All USD before taxes. No backups or additional services assumed. Idle time adds cost. These estimates do not enforce a cap.

## Local checks and future execution

Use Python 3.12 with requirements.txt and pytest. Run "python -m pytest -q test_confirm.py" for the randomization, schedules, phase lock, exclusions, exact statistics and reproducibility checks. "python rehearse.py" uses eight local workers and synthetic training. The short loopback runs in rehearsal.json are connectivity checks only. "python study.py plan scratch" regenerates the plan in a fresh folder. Preserve file bytes for the design checks.

Before any future approved rental, check the team quota and simultaneous availability, set a fresh budget and arrange supervised cost monitoring and teardown. Preserve the protocol hash externally before outcomes. Provisioning, credentials and teardown are separate from this runner. Verify all regions and sizes against the provider, secure the overlay, pin host keys and prepare a private JSON array with region, size, public and private (overlay) address fields in slot order. The runner checks the inventory declaration and routes. It cannot attest to CPU tenancy or enforce a spending limit.

Use study.py live with a fresh campaign directory, --inventory, --key, --known-hosts, --stage and --limit. Start with F0 limit 1. Review clocks, CPU and transfer before completing F0 and F1. Run study.py freeze on the same campaign directory, record the returned SHA-256 independently, then supply it with --lock-sha256 for F4 and study.py report. The report replays logs and validates checksums. Any future change to CPU family, analysis or timing gates must be documented before collection.
## Account availability snapshot on 14 December 2026

The team console showed 0 of 10 Droplets in use. The bundled Regular Intel CPU-Optimized c-4 was selectable in NYC1 and LON1. SFO3 and TOR1 disabled the size. The original geography is therefore blocked. The regular four-core General Purpose option was also unavailable across the target set. The v5 General Purpose four-core size in SFO3 displayed a team-tier restriction. No support ticket or order was submitted.

SFO2, NYC1, SGP1 and LON1 displayed matching c-4 options at $0.125 per hour per worker. BLR1 was another selectable location. These observations do not guarantee allocation of two machines per site. This optional plan substitutes SFO2 and SGP1. Singapore changes propagation delays relative to Toronto, so that option tests geographical transfer at the same fixed deadline. Choose only one plan before collection. The two plans use the same randomized networks and should not be counted as independent samples. Recheck availability at the time of any approved rental.
