# Robotarium prepared batch â€” protocol 1.3

**Account approved for submission: the first four trials are accepted and queued; 36 remain unsubmitted.**
All four conditions for seed 910001 showed `Submitted` on December 11, 2026. No completed physical results were available at the recorded observation. The dashboard showed queue position 37 of 42.

| Condition | Accepted experiment |
| --- | --- |
| Persistent / single cue | [PS 910001](https://www.robotarium.gatech.edu/experiment/6b1c21ff809a4d4ef6441f90) |
| Rotating / uncertain evidence | [RU 910001](https://www.robotarium.gatech.edu/experiment/6b1c22cc809a4d4ef6441f91) |
| Persistent / uncertain evidence | [PU 910001](https://www.robotarium.gatech.edu/experiment/6b1c22e930d01d7762218dba) |
| Rotating / single cue | [RS 910001](https://www.robotarium.gatech.edu/experiment/6b1c270b809a4d4ef6441fe2) |

The original account-review rejection is retained in `submission_history.json`; it no longer blocks submission.
All numerical results in this folder are from the **local simulator**, not physical robots.
The folder date is December 10, 2026 (America/Los_Angeles); UTC records can be December 11.

## Files and provenance

- `physical_plan.json`: immutable plan and predictions frozen before the submission attempt. Its trial statuses describe preparation at freeze time.
- `physical_status.json` and `submission_manifest.json`: current queue status, trial IDs, and returned-file inventory; historical rejection is retained separately.
- `scripts/`: 40 standalone entries, four conditions Ã— ten paired seeds (910001â€“910010). Only organization, mechanism, and seed differ from `template_v1_3.py`.
- `simulation_validation/`: completed calibration and holdout evidence, described below.
- `publication_checksums.json`: SHA-256 inventory of published files (excluding itself).

No physical measurement files are available. A `returned/` directory will be added when hardware outputs are actually retrieved, preserving original files with hashes and trial provenance.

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

Held-out rotating-minus-persistent contrasts were +0.30 for single cue (95% paired-seed bootstrap interval [0.20, 0.40]) and âˆ’0.25 for uncertain evidence ([âˆ’0.30, âˆ’0.20]). The interaction was +0.55 ([0.4667, 0.65]). These are simulator estimates from ten paired seeds, not independent robot observations.
The zero response under rotating uncertain evidence follows from the designed two observations per recipient versus the three-observation threshold; it is not a new physical finding.

The audit checked 120 summary/stdout round trips, 30 matched four-condition seed blocks, 90 identical information-phase trajectory comparisons, and 4,320 proximity dwells. Maximum total simulated duration was 418.572 s, minimum robot-centre separation 0.24089 m, and maximum wheel-rim speed 0.19 m/s. These checks do not guarantee hardware performance.

## Physical protocol and remaining gate

Trials use eight robots, full initialization, official safety barriers, an explicit stop, and a 600-second portal estimate. Both organizations have 12 scheduled virtual cue opportunities under identical planned motion: six each to two recipients for persistent, and two each to six recipients for rotating. This tests controlled virtual information, not onboard radio communication.

The first four-condition seed block has been submitted. The frozen plan requires checking physical execution and measurement retrieval before submitting the remaining 36 trials. Physical transfer of the JSON/NPZ exports remains untested. Retain failures and zeros, and never pool physical measurements with simulator results.
