# Robotarium hardware experiments

| Study | Hardware records | Evidence |
| --- | --- | --- |
| [A · Cue allocation and navigation](2026-12-10_protocol_1_3/) | All 40 trials completed across ten matched seeds | [Hardware results](2026-12-10_protocol_1_3/hardware_40/) · [40 logs and nine videos](2026-12-10_protocol_1_3/returned/) · [Simulator validation](2026-12-10_protocol_1_3/simulation_validation/) |
| [B · Capacity crossover](2026-12-17_capacity_B1/) | 40 submissions recorded on 17 December 2026 | [Submission IDs](2026-12-17_capacity_B1/submissions.csv) · [Frozen predictions](2026-12-17_capacity_B1/plan.json) · [Simulator results only](2026-12-17_capacity_B1/summary.json) |

## Trajectory analysis

[All 40 recordings](2026-12-10_protocol_1_3/trajectory_reconstruction/cohort/) cover the six cue tours, and 39 cover navigation through the deadline. PS 910010 ends during the waiting period. Across the complete recordings the median endpoint discrepancy was 7.3 mm and video geometry combined with logged confidence reproduced 233 of 234 recipient decisions.

- [Three-page trajectory atlas](2026-12-10_protocol_1_3/trajectory_reconstruction/cohort/atlas.pdf)
- [Individual checks and track hashes](2026-12-10_protocol_1_3/trajectory_reconstruction/cohort/runs.csv)
- [Development tracks](2026-12-10_protocol_1_3/trajectory_reconstruction/results/) and [36 follow-up tracks](2026-12-10_protocol_1_3/trajectory_reconstruction/cohort/tracks/)
- [Reconstruction code](2026-12-10_protocol_1_3/trajectory_reconstruction/) and [source recording inventory](2026-12-10_protocol_1_3/trajectory_reconstruction/cohort/sources.csv)

## Using the archive

Each dated folder contains its own scripts, analysis instructions and SHA-256 inventory. The hardware series have separate endpoints. Study A measures confident arrival at a deadline. Study B counts completed shuttle trips. All study B evidence of motion here comes from simulation. The two response rules within study A are separate from these study labels.
