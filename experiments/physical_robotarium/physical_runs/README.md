# Robotarium hardware experiments

| Study | Hardware records | Evidence |
| --- | --- | --- |
| [A · Cue allocation and navigation](2026-12-10_protocol_1_3/) | All 40 trials completed across ten matched seeds | [Hardware results](2026-12-10_protocol_1_3/hardware_40/) · [40 logs and nine videos](2026-12-10_protocol_1_3/returned/) · [Simulator validation](2026-12-10_protocol_1_3/simulation_validation/) |
| [B · Capacity crossover](2026-12-17_capacity_B1/) | 40 submissions recorded on 17 December 2026 | [Submission IDs](2026-12-17_capacity_B1/submissions.csv) · [Frozen predictions](2026-12-17_capacity_B1/plan.json) · [Simulator results only](2026-12-17_capacity_B1/summary.json) |

## Trajectory analysis

For study A, the [reconstruction pipeline](2026-12-10_protocol_1_3/trajectory_reconstruction/) estimates the motion of eight robots from four recordings at seed 910001. It matched 152 of 152 logged proximity episodes and reproduced all 24 recipient arrival decisions. Median discrepancy at the 32 endpoints was 7.3 mm. Full-path accuracy is unknown.

- [Trajectory and encounter figures](2026-12-10_protocol_1_3/trajectory_reconstruction/results/trajectories.pdf)
- [Tracks, calibration, contact tables and sensitivity checks](2026-12-10_protocol_1_3/trajectory_reconstruction/results/)
- [Five additional video spot checks](2026-12-10_protocol_1_3/hardware_40/video_spot_checks.csv)

## Using the archive

Each dated folder contains its own scripts, analysis instructions and SHA-256 inventory. The hardware series have separate endpoints. Study A measures confident arrival at a deadline. Study B counts completed shuttle trips. All study B evidence of motion here comes from simulation. The two response rules within study A are separate from these study labels.
