# Robotarium hardware study — protocol 1.3

**All 40 hardware trials completed by 17 December 2026.** See the [full results and paired analysis](hardware_40/), [run table](hardware_40/runs.csv), [submission manifest](submission_manifest.json) and [original returns](returned/).

Across ten matched seed blocks, rotating the cues changed the fraction of six recipients meeting the deadline by **+30.0 percentage points** for a single cue and **−23.3 points** for uncertain evidence. The difference between effects was **+53.3 points** (95% paired bootstrap interval 46.7 to 60.0). The three-observation threshold makes confidence impossible under rotating uncertain evidence. The physical outcome includes both confidence and timely arrival.

All 40 runs have hardware logs. Nine also have recordings in this archive. The [40-run reconstruction](trajectory_reconstruction/cohort/) includes 39 complete runs and the recorded portion of PS 910010. See the [atlas](trajectory_reconstruction/cohort/atlas.pdf) and [source inventory](trajectory_reconstruction/cohort/sources.csv). [Five additional recordings](hardware_40/video_spot_checks.csv) were used for scene checks.

## Video reconstruction for seed 910001

The [pipeline and validation report](trajectory_reconstruction/) include [four reconstructed track sets and supporting tables](trajectory_reconstruction/results/) and [two pages of figures](trajectory_reconstruction/results/trajectories.pdf). The video analysis matched all 152 logged proximity episodes by pair within 0.5 seconds and reproduced all 24 recipient arrival classifications. Median position error across 32 endpoints was 7.3 mm. Full-path errors remain unknown because the controller did not return its original pose arrays.

## Physical results for seed 910001

Each of the four [hardware logs and recordings](returned/) documents an eight-robot run. All four logs report a completed six-tour schedule, 36 tour contacts and 12 selected proximity-gated virtual exchanges. The primary outcome counts initially uninformed robots that were confident and within 0.28 m of their assigned target at the deadline. Final poses and the last confidence state reproduce all four counts. First-arrival records give the same counts here.

| Portal record | Condition | Arrived | Confident | Tour completion, nominal s | Log | Video |
|---|---|---:|---:|---:|---|---|
| [TNC v1.3 PS seed 910001](https://www.robotarium.gatech.edu/experiment/6b1c21ff809a4d4ef6441f90) | persistent / single cue | 2/6 | 2/6 | 146.223 | [log](returned/tnc_v13_ps_910001/log.txt) | [MP4](returned/tnc_v13_ps_910001/robotarium_video.mp4) |
| [TNC v1.3 RU seed 910001](https://www.robotarium.gatech.edu/experiment/6b1c22cc809a4d4ef6441f91) | rotating / uncertain evidence | 0/6 | 0/6 | 147.906 | [log](returned/tnc_v13_ru_910001/log.txt) | [MP4](returned/tnc_v13_ru_910001/robotarium_video.mp4) |
| [TNC v1.3 PU seed 910001](https://www.robotarium.gatech.edu/experiment/6b1c22e930d01d7762218dba) | persistent / uncertain evidence | 1/6 | 2/6 | 148.467 | [log](returned/tnc_v13_pu_910001/log.txt) | [MP4](returned/tnc_v13_pu_910001/robotarium_video.mp4) |
| [TNC v1.3 RS seed 910001](https://www.robotarium.gatech.edu/experiment/6b1c270b809a4d4ef6441fe2) | rotating / single cue | 3/6 | 6/6 | 148.104 | [log](returned/tnc_v13_rs_910001/log.txt) | [MP4](returned/tnc_v13_rs_910001/robotarium_video.mp4) |

Rotating minus persistent was +1/6 with single cues and −1/6 with uncertain evidence. Their difference was +2/6. This is one paired seed. It cannot establish a population effect. The zero under rotating uncertain evidence is expected because two observations cannot reach the threshold of three.

The portal supplied log.txt and MP4 for each trial, with no return messages or separate data downloads at retrieval. The logs contain initialization and start records, an unrelated Matplotlib 3D import warning and a complete final JSON line. The scripts printed these summaries after navigation. Timing in the summaries follows controller steps. Video duration includes other activity. Without NPZ traces, continuous safety margins and full path matching cannot be independently reconstructed. The remaining 36 submissions used the frozen scripts without protocol changes.

See [hardware provenance](hardware_910001.json) for completion times, video durations, checksums and the file inventory. The original rejected attempt remains in [submission history](submission_history.json). The first four submission times in the manifest use portal display strings. Later UTC submission times record the local observation at the submission click.

For RS and PS at seed 910005, the portal confirmed both experiment IDs after a browser interruption. The manifest preserves the displayed creation minute and leaves the exact click times blank.

## Files and provenance

- `physical_plan.json`: immutable plan and predictions frozen before the submission attempt. Its trial statuses describe preparation at freeze time.
- `physical_status.json` and `submission_manifest.json`: completion status, trial IDs and returned-file inventory. The historical rejection is retained separately.
- `scripts/`: 40 standalone entries, four conditions × ten paired seeds (910001–910010). Only organization, mechanism, and seed differ from `template_v1_3.py`.
- `simulation_validation/`: completed calibration and holdout evidence, described below.
- `publication_checksums.json`: SHA-256 inventory of published files (excluding itself).

The `returned/` directory stores the unmodified physical logs and recordings grouped by run ID. Simulator output is kept separately.

## Simulator results

All 80 calibration trials and 40 held-out trials passed the recorded simulator checks.
The simulator was pinned to commit `2b1b6136a242c164e53081b794ebf10d904cbaae`.
Mean fraction of the six initially uninformed robots arriving before the deadline:

| Organization / mechanism | Calibration (20 seeds) | Holdout (10 seeds) |
| --- | ---: | ---: |
| Persistent / single cue | 0.2333 | 0.2333 |
| Rotating / single cue | 0.4833 | 0.5333 |
| Persistent / uncertain evidence | 0.2333 | 0.2500 |
| Rotating / uncertain evidence | 0.0000 | 0.0000 |

Held-out rotating-minus-persistent contrasts were +0.30 for single cue (95% paired-seed bootstrap interval [0.20, 0.40]) and −0.25 for uncertain evidence ([−0.30, −0.20]). The interaction was +0.55 ([0.4667, 0.65]). These are simulator estimates from ten paired seeds, not independent robot observations.
The zero response under rotating uncertain evidence follows from the designed two observations per recipient versus the three-observation threshold; it is not a new physical finding.

The audit checked 120 summary/stdout round trips, 30 matched four-condition seed blocks, 90 identical information-phase trajectory comparisons, and 4,320 proximity dwells. Maximum total simulated duration was 418.572 s, minimum robot-centre separation 0.24089 m, and maximum wheel-rim speed 0.19 m/s. These checks do not guarantee hardware performance.

## Physical protocol

Trials use eight robots with initialization, barrier certificates and a final stop. Both organizations schedule 12 virtual cue opportunities under the same intended movement. Persistent gives six each to two recipients. Rotating gives two each to six recipients. This tests controlled virtual information, not onboard radio communication.
