# Eight-VM GossipSub robustness study

**Prepared locally on 13 December 2026. No machines allocated. No cloud results for this design.**

This study tests whether delay-informed scheduling transfers from 32 to 128 peers across four regions and whether optimizing fixed-window overflow improves on a competitor that ignores the window boundaries. [Open the offline cost calculator](budget.html).

## Recommended budget

Choose one design before collecting outcomes. Both include the same first 39 trials and share seed namespaces. Do not count them as independent replications or combine their results.

| Scope | Trials | Publications | Estimated hours | Compute + transfer | Central estimate |
|---|---:|---:|---:|---:|---:|
| Full robustness study | 809 | 647,200 | 11.74–15.61 | $12.76–17.65 | $14.47 |
| Focused four-way comparison | 159 | 127,200 | 2.71–3.87 | $2.90–4.26 | $3.44 |
| Readiness and calibration alone, already included | 39 | 31,200 | 1.04–1.70 | $1.06–1.74 | $1.37 |

These estimates cover only the eight-VM study. They exclude taxes, extended pauses, repeat campaigns and earlier two-VM work. A $20 gross planning allowance for the full run provides some margin. The estimate and calculator do not enforce a spending cap.

The plan uses eight matching CPU-optimized c-4 Droplets, each with four dedicated vCPUs and 8 GiB of RAM. Dedicated CPUs reduce scheduling variability compared with the shared workers in calibration. The [published rate](https://www.digitalocean.com/pricing/droplets) is $0.125 per VM-hour, or $1 per fleet-hour. Six private links join the four regional VPCs. [Inter-datacenter VPC traffic](https://docs.digitalocean.com/products/networking/vpc/details/pricing/) costs $0.01/GiB. No managed databases, snapshots, separate storage, NAT gateways or backups are planned.

Each trial includes 15 seconds of warmup, 20 seconds of publication and 5 seconds of drain. The second two-host calibration had a median start interval of 45.54 seconds. We model 50, 55 or 65 seconds per trial including orchestration and 30, 45 or 60 minutes for setup, fitting, review and cleanup. The full run has a theoretical compute floor of $8.99 without overhead or traffic.

Two-host private outbound measurements averaged 0.01243, 0.02877 and 0.06776 GiB for 16, 32 and 64 peers. The 128-peer estimate doubles the last value and scales by 6/4 for mesh degree. We multiply by 1.5–3 for four regions, more remote peers, and traffic outside measurement. These are planning assumptions. Compare with actual counters after readiness and before scaling. No prior eight-host measurements are available.

## Experimental protocol

Two hosts each in SFO3, NYC3, TOR1 and LON1, in that slot order twice. Peers are assigned by index modulo eight. Each VM runs two of the 16 publishers. Each publisher sends 50 messages of 512 bytes at a 400 ms period. The aggregate rate is 40 messages/s. All comparisons use fixed 20 ms validator windows, a 140 ms deadline and no artificial delay. Capacity 0 denotes unlimited. We retain one admission per window as the target from the second calibration without reselecting it after observing new outcomes.

| Stage | Purpose | Peers | Full capacities | Full runs | Focused runs |
|---|---|---:|---|---:|---:|
| F0 | Infrastructure checks | 16 | Unlimited | 3 | 3 |
| F1 | Calibration, including uncapped training | 32 | 0, 1, 2 | 36 | 36 |
| F2 | Comparison | 32 | 0, 1, 2, 4, 8 | 350 | 40 |
| F3 | Scale transfer | 64 | 1, 2, 4 | 210 | 40 |
| F4 | Scale transfer and primary comparison | 128 | 1, 2, 4 | 210 | 40 |

Each comparison cell contains ten matched topologies with randomized policy order. All arms in a block share the intended graph. Actual meshes can evolve differently. The full option retains random periodic, bursty and synchronized traffic as diagnostic arms. This adds the two new competitors to the former 589-trial plan. The focused option runs the four policies below at capacity one in F2–F4.

1. **Ordinary staggering** spaces all 16 publishers 25 ms apart in numerical order, cycling through regions.
2. **Region-grouped staggering** keeps that spacing and places all four publishers of a city together. It selects one of 24 city permutations and four common offsets of 0, 5, 10 or 15 ms by training overflow, with deterministic ties.
3. **Delay-aware competitor** uses each publisher-to-receiver median delay. It minimizes the mean pairwise proximity of predicted arrivals around a circular 400 ms cycle using a Gaussian penalty of width 12.5 ms, half the uniform gap. It uses neither validator capacity nor phase boundaries. Publisher zero anchors the otherwise arbitrary global rotation. I implemented this heuristic specifically for this comparison. It has no external benchmark validation.
4. **Curvature-guided scheduling** uses the existing empirical delay-block optimizer to minimize predicted overflow in 20 ms receiver windows at capacity one. Both free-phase optimizers use a 5 ms grid, a uniform start plus 16 seeded random starts and at most ten coordinate sweeps. A win would support this implementation in this setting. Establishing a universal law requires additional evidence.

Nine fresh uncapped periodic F1 trials supply 450 periods. The two-host delays and the synthetic rehearsal data never enter the live fit. Freeze all four vectors once and record the predictions file hash before F2. Reuse them unchanged across capacities and scales. Training overflow estimates are separate from the live endpoint.

The primary family is F4 at capacity one. Compare guided scheduling separately against each of the three controls using the fraction of 800 × (peers − 1) eligible deliveries reaching a receiver within 140 ms of the send attempt. Missing deliveries fail. Report ten paired differences, means, win counts, exact two-sided sign-flip p-values and Holm-adjusted p-values for the three primary comparisons. Other cells are secondary. A sensitivity interval counts cross-VM arrivals with ±8 ms timestamp uncertainty and treats same-VM timing as local. These bounds do not describe statistical uncertainty.

Require 100 scheduled sends per VM, median absolute publication error at most 1 ms and p95 at most 3 ms per VM and pooled. Require a connected mesh, no failed sends or dropped trace events, and at most 1 ms drift per worker. For each worker combine its maximum sampled chrony bound with drift. The worst pair, the two largest combined values, must sum to at most 8 ms. This exploratory allowance differs from the original strict 1 ms clock study. No guarantee exists that all four regions can satisfy it. Stop and retain failed runs for review. Never relax the threshold or replace measured trials selectively.

## Reproduction and execution boundaries

The bundle includes a Windows loopback worker, a Linux amd64 worker, Go sources, the controller, tests, Terraform, and two plans under plans/. The stored rehearsal is a short loopback exercise of 12 cases with eight worker processes, each using synthetic training data. It checks transport and schedule compatibility only.

From the extracted folder with Python 3.12, NumPy 2.5.5, pytest and Terraform available, the following commands are local checks. Terraform test uses a mocked provider. A fresh Terraform init may need a provider download.

    python -m pytest -q tests
    python rehearse.py
    python study.py plan scratch-full
    python study.py plan scratch-focused --scope focused
    terraform -chdir=infra init -backend=false
    terraform -chdir=infra validate
    terraform -chdir=infra test

Live execution is separate. No credentials, SSH keys or cloud inventory are bundled. The infrastructure template uses layout robust, an operator IPv4 /32, and a temporary registered SSH public key ID. Before any rental, verify eight matching sizes are available and arrange supervised teardown, including recovery if the dashboard session expires. The account quota alone does not assure regional availability. Keep Terraform state private. A plan should show eight workers, four study VPCs, six links, one tag and one firewall. The startup configuration sets private routes, and the controller checks every remote route before worker installation. SSH requires actual host keys independently verified and pinned. No provision or deletion operation is part of the Python runner.

For a future approved session, use the same scope and a new campaign folder throughout. The live command takes --inventory, --key, --known-hosts, --stage and a positive --limit. Inventory is the Terraform inventory output in JSON format in slot order. Start with one F0 trial and inspect clocks, timing and traffic. Finish F0 and F1 in order. Run study.py freeze with the campaign folder to generate predictions.json and retain the printed SHA-256 independently. F2–F4 and report require --lock-sha256 with that value. Report replays the logs. Failed or partial trials block continuation. The limit bounds trial count only. Track billed time separately and remove temporary resources when stopped. No study results have been published.
