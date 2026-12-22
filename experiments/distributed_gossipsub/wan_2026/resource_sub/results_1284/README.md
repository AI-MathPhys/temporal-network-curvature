# GossipSub WAN experiments · 1,284 trials

[All trials](trials.csv) · [Paired contrasts](contrasts.csv) · [Block differences](matched_blocks.csv) · [Delivery measurements](measurements/) · [Verification](verify.py)

**Calibrating publication times on the target network improved timely delivery compared with reusing the Amsterdam schedule.** In two uninterrupted Singapore deployments, the gains averaged 5.36 and 5.68 percentage points across six admission budgets. Independent delay-aware scheduling was competitive. Neither campaign established a 25% resource saving against both baselines.

These are two studies with different interventions. Use the paired topology blocks within each deployment for comparisons. The full trial count includes calibration, controls and excluded blocks.

| Study | Question | Calibration | Confirmation | Matched trials | Intact topology blocks |
|---|---|---:|---:|---:|---:|
| A · [Amsterdam](campaign_588/amsterdam/README.md) | Does joint scheduling and receiver allocation improve performance? | 12 | 192 | 192 | 8 |
| A · [Singapore transfer](campaign_588/singapore/README.md) | Do the original settings transfer across continents? | 0 | 384 | 360 | 15 |
| B · [Local calibration](campaign_696/README.md) | What changes when we hold the receiver allocation fixed? | 24 | 672 | 644 | 23 |
| **Total** | **1,284 trials** | **36** | **1,248** | **1,196** | **46** |

![Common-allocation study showing the two full deployments and both interrupted segments](campaign_696/SG696.png)

[Vector figure](campaign_696/SG696.pdf) · [Study B comparisons](campaign_696/comparisons.csv) · [Thresholds](campaign_696/thresholds.csv)

## Findings and scope

- **Study A** tested admission limits (T4) and persistent receiver queues (T6). In Amsterdam, guided and delay-aware scheduling both qualified at 43 total admission slots, versus 64 for staggering. The 32.8% difference is between the lowest qualifying tested budgets. It does not imply a corresponding cloud cost reduction. The original qualification result did not carry over to Singapore. At 64 slots, guided delivered a larger timely fraction than staggering on 20 of the 23 intact blocks across the two route sets. This count is descriptive. No Singapore FIFO condition attained 90% in an intact block.
- **Study B** compared four schedules on the Singapore routes using identical receiver allocations within each matched comparison. The primary contrast averages the six finite budgets within a block. Guided phases fitted on the new calibration beat transferred phases in 8/8 blocks on F1 and 7/8 on F3. The paired 95% intervals for the gains were 2.83 to 8.19 and 2.91 to 8.49 percentage points. The two shorter segments are descriptive. The calibrations differed in location, date and sample size. The comparison cannot isolate geography alone.
- **Reliability** required at least 90% timely delivery on seven of eight scheduled blocks per deployment. A mean above 90% is insufficient. Study B's locally guided uncapped controls passed only 4/8 and 5/8 blocks on F1 and F3. The proposed saving remains undetermined.

### Protocol and source material

[Study A plan](../confirmation/plan.json) · [Geography amendment](../continuation/geography.json) · [Study A interruption](../continuation/split.md) · [Study B protocol](../transfer696/README.md) · [Study B frozen phases](../transfer696/frozen.json) · [Deployment ledger](deployments.csv)

Each deployment used four dedicated c-4 machines in San Francisco, New York, London and either Amsterdam or Singapore. Each trial used 32 peers and 16 publishers sending 50 messages of 512 bytes each. A fresh GossipSub mesh formed for each condition. The 1,027,200 publications yielded 31,843,200 eligible non-origin message–recipient pairs. The outcome is first completion within 140 ms of actual send. Late, missing and rejected deliveries fail.

**All trials are retained.** Of 1,284 trials, 1,283 passed quality checks. Study A block F3/6 and study B block F2/4 spanned machine replacements, so all 24 and 28 trials in those blocks are excluded from paired estimates. The sole timing failure was already in B F2/4. The `a` and `b` suffixes distinguish machines before and after each interruption. Labels restart in each study. A startup stopped before the first measurement in B and is documented in its report.

## Data guide

| File | Contents |
|---|---|
| [trials.csv](trials.csv) | One row per trial. Use `analysis=matched` for inference. `quality` records technical validity independently. `trial` is unique. |
| [deployments.csv](deployments.csv) | One row per measured deployment, including GitHub run ID, source revision, ordered sites and frozen worker hash. |
| [host_timing.csv](host_timing.csv) | Four site-level publication error measurements per trial, in milliseconds. |
| [measurements/](measurements/) | Per-publication and per-recipient times in ten compressed NumPy files, one per deployment. |
| [matched_blocks.csv](matched_blocks.csv) | Within-block differences against each comparator. Negative differences favor the comparator. |
| [contrasts.csv](contrasts.csv) | 164 contrasts, win counts, paired bootstrap intervals and clock sensitivity. |
| [Study A calibration](campaign_588/amsterdam/pilot.csv) · [Amsterdam](campaign_588/amsterdam/F1-summary.csv) · [Singapore](campaign_588/singapore/comparisons.csv) · [Endpoints](campaign_588/singapore/endpoints.csv) | Original analysis tables, including the exploratory geographic breakdown. |
| [Study B trials](campaign_696/trials.csv) · [Comparisons](campaign_696/comparisons.csv) · [Thresholds](campaign_696/thresholds.csv) | Original follow-up tables. Blank thresholds mean the qualifying resource level is undetermined. |

`slots` is the network-wide admission budget per 20 ms. `jobs_s` is the FIFO service rate per receiver. Both are blank for uncapped trials. T4 uses policy-specific allocations in A and common allocations in B. `transfer` reuses the Amsterdam guided phases, `local` uses Singapore guided phases, `delay` uses the independent delay-aware fit, and `feedback` uses delayed backlog signals. The calibration-only `synchronized` policy aligns the publishers. `certain` and `possible` count completions with 132 and 148 ms cross-host cutoffs respectively. Same-host cutoffs remain 140 ms. `adverse_pp` compares the conservative guided result against the optimistic comparator. The clock analysis bounds uncertainty and does not change the primary deadline.

### Reading the numeric measurements

The array file is named `{campaign}_{deployment}.npz`. Select the first dimension with the zero-based `array_index` in the trial table. The other dimensions are ordered by message ID minus one (800) and peer ID (0–31). The host slot is the peer ID modulo four. `sent_ns` and `target_ns` use the trial start as time zero. `publisher` holds the originating peer. `latency_ns` is the signed time from send to first delivery or FIFO completion. The minimum signed 64-bit integer denotes either the originating peer or no completion. Retain all other values, including negative measured latencies. `slots` contains 32 per-peer allocations, all zeros when uncapped.

```python
import numpy as np
with np.load("measurements/B_F1.npz", allow_pickle=False) as data:
    delay = data["latency_ns"][0]
    eligible = data["publisher"][0, :, None] != np.arange(32)
    received = delay != np.iinfo(np.int64).min
    timely = eligible & received & (delay <= 140_000_000)
    print(timely.sum() / eligible.sum())
```

## Verification and reproduction

From this directory, using Python 3.12 and NumPy, run the following commands. Matplotlib is needed only for the figure.

```sh
python verify.py
python analyze.py
python campaign_696/plot.py
```

The [verifier](verify.py) checks [file hashes](SHA256SUMS), all public timing arrays against the trial counts, geographic counts and paired results against the campaign tables. The [analysis](analyze.py) regenerates both combined contrast tables. Intervals use 4,000 paired resamples of intact topology blocks within each deployment. They measure variation across the observed blocks. They do not measure between-deployment variation. Two-block intervals are omitted. Run the checksum verification before regenerating files since figure metadata and numerical formatting may vary by software version.

The numeric release omits private infrastructure logs, access material and machine identifiers. The [exporter](build_measurements.py) documents how the private source files were checked and converted. `source_checksums_sha256` identifies the original per-trial hash list. The [Singapore transfer audit](campaign_588/singapore/report.py), [endpoint analysis](campaign_588/singapore/endpoints.py) and [study B audit](../transfer696/audit.py) require the original operator archives. No cloud account is required to reproduce the delivery outcomes and paired comparisons here.
