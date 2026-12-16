# Two-site GossipSub pilot · 12 December 2026 (Pacific)

**Clock check failed. Seven live diagnostics completed. Zero of 39 planned trials qualified.**

We ran Go libp2p GossipSub over a private DigitalOcean connection between San Francisco (SFO3) and New York (NYC3). Each Ubuntu 24.04 VM had four shared Intel vCPUs, 8 GB RAM and 240 GB local storage. The original dedicated plan was unavailable. We kept the protocol's 1 ms clock requirement. After testing alternate time sources, the final preflight estimate was 6.44 ms. The 14 checks bracketing the diagnostics ranged from 6.36 to 7.16 ms. These values estimate uncertainty. They do not measure the actual difference between the clocks.

## What the traffic showed

Each run used 16 publishers, 800 scheduled messages of 512 bytes, a 15 s warmup, 20 s publishing period and 5 s drain. Delivery counts include each message at most once per eligible receiver, excluding the publisher. They cover the full observation window. No 140 ms deadline result, phase fit or confirmatory comparison is claimed.

| Peers | Schedule | Validator cap per 50 ms | Runs | Unique deliveries | Cross-site deliveries | Delivery fraction |
|---:|---|---:|---:|---:|---:|---:|
| 16 | Regular | Unlimited | 3 | 36,000 / 36,000 | 19,200 / 19,200 | 100% |
| 32 | Regular | 2 | 1 | 20,354 / 24,800 | 10,290 / 12,800 | 82.07% |
| 32 | Bursty | 2 | 1 | 18,394 / 24,800 | 9,353 / 12,800 | 74.17% |
| 32 | Synchronized | 2 | 1 | 13,772 / 24,800 | 7,202 / 12,800 | 55.53% |
| 32 | Staggered | 2 | 1 | 24,795 / 24,800 | 12,795 / 12,800 | 99.98% |

All meshes were connected. All 5,600 messages were published without send failures or dropped trace events. Per-run median absolute publication error peaked at 0.2174 ms and the highest 95th percentile was 0.6755 ms (rounded up), below the 1 ms and 3 ms limits respectively. The largest per-VM interval-average CPU utilization was 7.76% across four vCPUs. Peak worker memory was under 66 MiB. These measurements cover at most 32 peers.

The 44.45 percentage point gap between staggered and synchronized traffic is descriptive. Each capped schedule ran only once. The actual GossipSub meshes may differ. Clock uncertainty can also change how arrivals fall into validation windows. Do not use these data for calibration, hypothesis tests or evidence of a universal law. Validate a tighter cross-site time reference before repeating the original pilot.

## Cost and cleanup

The two machines ran for roughly 12–14 minutes each at $0.095 per VM-hour. Compute was approximately $0.04. The measured portions of the runs used 148.23 MiB of private outbound traffic, about $0.0015 at $0.01/GiB. Counters exclude startup, warmup and teardown. Allow roughly $0.05 for this session, subject to actual billed usage, taxes and applicable credits. This is an estimate, not an invoice.

Both VMs were destroyed and the team showed zero Droplets in use. The temporary peering link, firewall and SSH key were removed. Only the free regional default networks remain. There were no attached volumes, snapshots, automatic backups, or managed databases created by the pilot.

## Reproducibility

The CSV contains per-run metrics. The local design file records the planned diagnostic subset. Each run folder contains its manifest, two compressed event streams, resources, post-run time checks and checksums. The raw archive contains private network addresses and is intended for local review. From the setup directory, run `.venv/Scripts/python.exe audit_diagnostic.py` to verify hashes and reconstruct the CSV from the raw logs. The calibration loader rejects these results by design.
