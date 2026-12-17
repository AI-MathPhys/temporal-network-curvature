# TNC Robotarium hardware results · protocol 1.3

All 40 accepted jobs completed by 17 December 2026 at 15:11:55 UTC. Each of the ten seeds 910001–910010 was run under all four conditions. Rotation helped when one successful cue sufficed and hurt when three observations were required. Both directions held in every seed.

## Hardware outcomes

The frozen controller counts initially uninformed robots that were confident and within 28 cm of their own target at the navigation deadline. Six robots per trial contribute to this count. The independent units for uncertainty estimates are the ten matched seed blocks.

| Condition | Code | Confident | Reached at least once | At deadline |
|---|---|---:|---:|---:|
| Persistent, single cue | PS | 20/60 | 16/60 | 16/60 (26.7%) |
| Rotating, single cue | RS | 59/60 | 36/60 | 34/60 (56.7%) |
| Persistent, uncertain evidence | PU | 20/60 | 17/60 | 14/60 (23.3%) |
| Rotating, uncertain evidence | RU | 0/60 | 0/60 | 0/60 (0%) |

Differences are in percentage points. Percentile intervals use 10,000 paired bootstrap resamples of whole seed blocks with the simulator analysis RNG seed 92017. Simulation and hardware are kept separate.

| Contrast | Hardware | 95% bootstrap interval | Matched simulator | Earlier simulator calibration (20 seeds) |
|---|---:|---:|---:|---:|
| RS − PS | +30.0 | +23.3 to +36.7 | +30.0 | +25.0 |
| RU − PU | −23.3 | −28.3 to −18.3 | −25.0 | −23.3 |
| (RS − PS) − (RU − PU) | +53.3 | +46.7 to +60.0 | +55.0 | +48.3 |

The matched simulations produced 14, 32, 15 and 0 arrivals in PS, RS, PU and RU. Aggregate agreement is stronger than individual agreement. Hardware matched simulator counts in 27/40 runs and the exact set of arriving recipients in 26/40. The virtual responses matched across all 40 pairs by design. Physical motion can still change who reaches a target, even with identical cue responses.

## Interpretation

Each trial allocated 12 virtual cue opportunities over 36 scheduled physical visits. Persistent allocation reached two recipients six times each. Rotation reached all six twice each. The three-observation rule therefore guarantees zero confident recipients under rotating uncertain evidence. The hardware tests the transfer of a controlled cue-allocation mechanism to physical navigation. It does not independently establish a universal law or test onboard radio transmission. In the rotating single-cue case 59 robots became confident but only 34 met the deadline criterion. Navigation is an important source of loss.

## Data quality and sensitivity

- The dashboard showed 40 completed titles and IDs matching the manifest. All 40 distinct logs had initialization, a successful start and a final JSON record. Recomputing confidence from the exchange histories and arrival from the final poses reproduced every recorded deadline result. All 1,440 scheduled contacts and 480 selected exchanges passed the logged distance and dwell checks. All 40 logs had 38 raw proximity episodes. Tours ended between 145.596 and 180.411 nominal seconds, inside the 300.003-second window.
- Four jobs logged repeated middleware startup failures before successful initialization (PU 910003, RS 910006, PU 910008, PS 910009). These are repeated messages within four jobs. Retaining all runs is the primary analysis. Dropping all four affected blocks gives +52.8 points. Excluding just the first block, used earlier for development checks, gives +55.6 points.
- Five recipients entered the tolerance region and later left (PU 910002, 910004, 910009 and RS 910002, 910008). Using first entry instead gives +61.7 points. One PU 910009 final distance exceeded the cutoff by only about 0.05 mm. Recalculating the deadline contrast at 26 and 30 cm gives +53.3 and +60.0 points. These are secondary sensitivity checks.
- Final logged reference points were closer than 20 cm in 22 runs, with a minimum of 14.9 cm in RU 910003. Camera-visible body centers and pose reference points differ. For the four retry runs and RU 910003, the [video check](video_spot_checks.csv) uses the first block's frozen camera map and a frame 4.52 seconds before the end of each recording, based on the first block's timing. It matches visible centers to logged positions projected 3 cm forward using logged headings. Per-run median residuals were 5.2–8.0 mm. The closest logged case showed about 21.0 cm between the nearest visible centers. This is a scene consistency check using spatial matching. It cannot verify identities, continuous safety, stopping or every trajectory. One video, PS 910009, lasts 621.76 seconds including startup overhead. The trajectory analysis uses the first qualifying eight-robot layout to handle long startups.
- The portal provided no separate trajectory files. The [trajectory study](../trajectory_reconstruction/cohort/) covers all 40 trials with 39 complete recordings and one partial recording. The [return archive](../returned/) contains all 40 logs and nine videos. The other recordings are listed by experiment URL and SHA-256 in the [source inventory](../trajectory_reconstruction/cohort/sources.csv).

## Files and reproduction

[Run table](runs.csv) · [Paired estimates](summary.json) · [Log checksums and experiment links](receipts.json) · [Original logs and videos](../returned/) · [Frozen plan](../physical_plan.json)

Run the following from this directory in a clean Python 3.12 environment. The scripts use the adjacent archive and do not access the portal. The hardware analysis checks the published checksums before regenerating the tables. Keep assertions enabled.

```sh
python -m pip install -r requirements.txt
python -B analyze.py
python -B video_check.py
```

For reconstruction of the four pilot recordings, use the [separate environment and instructions](../trajectory_reconstruction/README.md) with the parent of this directory as BATCH. The five additional checks compare individual scenes and do not generate continuous tracks.
