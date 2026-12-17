# Robotarium 1.3 video reconstruction

**[All 40 trials](cohort/) · [Trajectory atlas](cohort/atlas.pdf) · [Track inventory](cohort/runs.csv)**

The full study covers 39 complete tracks and one recording that ends after the cue tours. The four development recordings and their original outputs below remain unchanged. The [follow-up guide](cohort/README.md) documents time registration for long startups, border recovery, missing data and pooled checks.

## Development block · seed 910001

[Two-page trajectory and encounter figures](results/trajectories.pdf) · [Numerical summary](results/summary.json) · [Endpoint audit](results/endpoints.csv) · [Input recordings and logs](https://github.com/AI-MathPhys/temporal-network-curvature/tree/4ea8746df6beed575895120f7b5c71d7f96738d8/experiments/physical_robotarium/physical_runs/2026-12-10_protocol_1_3/returned)

## What the recordings establish

All four physical runs produced the same six beacon–recipient edges and the same counts per edge. Each beacon made six scheduled visits to each of its three recipients. Returning to the starting row after the last tour produced **two additional proximity episodes per run** without another scheduled visit. Recipients 3 and 6 therefore had seven proximity episodes each. Recipients 2, 4, 5 and 7 had six each.

Only 12 of the 36 visits in each run carried a virtual cue. The controller assigned six cues each to recipients 3 and 6 in the persistent condition and two each to all six recipients in the rotating condition. The video verifies the physical opportunities. The controller logs identify cue transmission, success, and confidence. Use the cue counts to model the response to information. Counting all physical encounters as transmissions would erase the experimental contrast.

| Condition | Median endpoint error across 8 robots | Video recipients within 0.28 m of their targets | Logged arrivals |
|---|---:|---|---:|
| PS • persistent, single cue | 7.0 mm | 3, 6 | 2/6 |
| RS • rotating, single cue | 11.5 mm | 3, 6, 7 | 3/6 |
| PU • persistent, uncertain evidence | 5.3 mm | 3 | 1/6 |
| RU • rotating, uncertain evidence | 7.7 mm | none | 0/6 |

The same IDs qualified by final geometry in the logs and the video. All in-range recipients were also confident. The closest decision was RS recipient 3 at 263 mm by video and 260 mm in the log against a 280 mm cutoff. PU recipient 3 was at 254 mm by video and 245 mm in the log. The controller remains the source of record.

Rotation gained one arrival with single cues and lost one with uncertain evidence. In RU, two observations cannot reach the programmed confidence threshold of three. This one seed supports implementation checks. It cannot estimate population effects or establish a general law.

![Reconstructed navigation paths](results/paths.png)

## Validation

- The four recordings contain 40,669 decoded frames including setup and trailing footage. The estimated six-minute experiment windows contain 9,091 frames per run at 25 fps, or 290,912 robot positions. All were detected directly. Glare recovery supplied 28 positions for RU robot 7 around video time 354 s. No missing positions were filled by interpolation.
- Seeded starting locations determine identities. Every backward nearest-neighbor step on the same detections agreed with forward assignment. Maximum frame step was 10.71 px against minimum simultaneous separation of 104.97 px. All 32 final positions were nearest the corresponding logged robot. These checks did not reveal identity swaps. No independent per-frame identity labels exist.
- For each recording, the camera map and body offset were fitted on the other three runs without any final poses. Across 32 endpoints the errors had median **7.30 mm**, mean **9.98 mm**, 95th percentile **32.75 mm** and maximum **45.69 mm**. An otherwise comparable camera fit without heading correction gave median 30.53 mm. The 24 recipient errors had median 6.84 mm and maximum 14.54 mm. The three largest position errors were RS beacons 0 and 1 and RU beacon 1. Their heading estimates were off by roughly a quarter turn. Avoid using these tracks for precise steering or derivative estimates.
- This is a development check. We inspected all four recordings during algorithm development. The reported values describe agreement at endpoints, not accuracy throughout the path. The hardware did not return the full pose arrays. Three-run folds share calibration data, so these errors are descriptive. The next seed can be evaluated with the fixed pilot calibration.
- A detector independent of the test run’s logged encounter list scans all 28 pairs during the information phase. At 0.46 m entry, 0.30 s continuous dwell and 0.54 m reset, it produced 152 episodes. All 152 matched one-to-one by pair within 0.5 nominal seconds. At 0.25 s, 133 matched. Median absolute event-time discrepancy was 0.152 s, 95th percentile 0.271 s and maximum 0.304 s. Video detections were typically 0.152 s early. With a one-second matching tolerance both 0.44 m and 0.48 m entry radii also matched all episodes.
- A separate check used the controller's 144 scheduled dwell intervals. In every one, estimated distances stayed inside 0.46 m over the sampled dwell, including all 48 virtual cue opportunities. The maximum sampled distance was 0.431 m. Shifting the alignment by ±0.30 s preserved all 144 checks, clamping negative windows to the first full dwell. At logged contact time, absolute distance discrepancy had median 5.96 mm, mean 6.26 mm and maximum 19.57 mm. These checks do not verify the controller's separate 25 mm waypoint tolerance at every step.
- Timing differs even with similar routes. During active tours, comparing persistent to rotating at the same nominal times gave median beacon displacements of 144 mm for single cues and 33 mm for uncertain evidence. At matched fractional progress through the 36 logged stages the medians were 7.4 and 6.6 mm. Stage alignment uses logged transitions and intentionally removes differences in speed and waiting. These two analyses answer different questions.
- During navigation the estimated controller reference points came within 0.171 m for PU robots 5 and 7 near nominal time 342 s, and 0.195 m for RS robots 2 and 4 near 360 s. The latter pair is also less than 0.20 m apart in the final logged poses. Camera-mapped visible chassis centers remained at least 0.230 m apart across the recordings. Reference points and chassis centers differ. The controller uses a 0.03 m projection and a 0.20 m barrier parameter. These are proximity flags, not evidence of collisions or a continuous safety guarantee.

![Proximity episodes, virtual cues and validation errors](results/events.png)

## Method and assumptions

1. Decode 1920 × 1080 footage and verify 40 ms presentation intervals. Threshold dark bodies, close small holes, filter contours and locate minimum-area rectangle centers. Use a bright-plus-dark mask when glare breaks a dark contour. Align to the known initial layout and solve the one-to-one minimum-distance assignment between consecutive frames with a 30 px step limit.
2. Apply a five-frame coordinate median. Resolve the four possible orientations of each nearly square chassis using green and blue LED directions and temporal continuity. A dynamic program penalizes abrupt quadrant changes. Marker scores are heuristic signal strengths. They are not probabilities.
3. Estimate navigation onset from the first post-300 s movement over 12 pixels from the stationary baseline, subtracting 0.22 s for movement and sampling lag. Infer experiment start using 300.003 nominal seconds and an assumed 30 controller steps per real second at 0.033 nominal seconds per step. Video and controller clocks lack a common timestamp. Preserve both coordinates in time. Do not adjust the offset to maximize contact matches.
4. Fit a robust polynomial camera mapping with linear, quadratic and radial cubic terms plus a heading-dependent offset. The sparse anchors are the prescribed nominal station coordinates sampled at the other trials’ logged waypoint times and during their waiting period. The fitted offset is approximately 30 mm behind the observed center. This is an empirical coordinate correction. Calibrating against prescribed stations limits interpretation of path similarity at those stations.
5. Evaluate held-out endpoints and pairwise distances. Reconstruct episodes independently, then match by pair and time. Audit logged visits and cue opportunities separately. Never infer a robot's internal knowledge from its movement.

## Reproduce locally

Use Python 3.12 and run the commands below from this directory. The [parent folder](../) contains the original recordings, logs and publication checksums. Analysis checks the eight input hashes. The unit tests use the included results and can run without the videos.

    python -m pip install -r requirements.txt
    python -m unittest -v test_pipeline

To reproduce the analysis in a separate directory, run the following commands.

    python detect.py ..
    python markers.py ..
    python analyze.py .. --out reproduced
    python figures.py reproduced

Use a fresh cache directory when changing detection code. For individual complete follow-up blocks with local videos and a matching file inventory, pass --seed 910002 to detection and marker extraction. Then run the following with the updated batch and its checksums. Preserve the original calibration and use a separate output directory.

    python analyze.py .. --seed 910002 --frozen results/calibration.json --out results_910002
    python figures.py results_910002

Check camera framing, onset, ID continuity, endpoint discrepancies and timing sensitivity before pooling more trials. A changed camera or ambiguous association warrants separate review. No new runs, external submissions or modifications to the frozen scripts are required.

## Output guide

- `results/tnc_v13_*.npz` contains one track set per condition. Read with numpy.load. Arrays frame, video_s, nominal_s and information_phase have one entry per frame. Robot columns are IDs 0 through 7. raw_center_px is the observed image center, chassis_m the camera-mapped body center, and xy_m the corrected position estimate, each shaped [frames, 8, 2]. heading_rad, marker_score, glare_recovery and assignment_margin_px are [frames, 8]. Use the latter fields for diagnostic review. The tracks omit initialization and teardown.
- results/episodes.csv records independent video detections with their log matches. misses.csv lists unmatched log events. visits.csv compares estimated and logged distances over scheduled windows. edges.csv keeps video episodes, logged visits and virtual cues separate. sensitivity.csv varies the matching tolerance and entry radius. path_comparisons.csv contains same-time and stage-aligned comparisons.
- results/endpoints.csv includes target distances, identity checks and heading discrepancies. results/summary.json holds statistics, input hashes, time offsets and per-fold model coefficients. results/calibration.json stores the four-recording fit reserved for future seeds. Results are estimates derived from video. They do not replace raw hardware traces.
