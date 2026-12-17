# Trajectories from all 40 Robotarium trials

[Three-page atlas](atlas.pdf) · [Per-run checks](runs.csv) · [Numerical summary](summary.json) · [Source inventory](sources.csv) · [Original hardware outcomes](../../hardware_40/)

All 40 recordings cover the six cue tours. **39 recordings also cover navigation and the deadline.** PS 910010 stops during the wait before navigation. The reconstruction contains 359,256 observed trial frames across the 40 videos, with eight robot positions per frame. All coordinates are estimates from overhead video.

![Navigation by seed and condition](navigation.png)

## Agreement with hardware logs

| Camera evaluation | Videos with deadline | Robot endpoints | Median discrepancy | 95th percentile | Recipient decisions matched |
| --- | ---: | ---: | ---: | ---: | ---: |
| Development, leave one video out | 4 | 32 | 7.3 mm | 32.7 mm | 24/24 |
| Follow-up, fixed calibration | 35 | 280 | 7.3 mm | 16.5 mm | 209/210 |
| All complete videos | 39 | 312 | 7.3 mm | 16.8 mm | 233/234 |

Each robot's final reconstructed reference point was compared with its logged pose. The nearest logged ID agreed for 312/312 endpoints. The median discrepancy before heading correction was 30.9 mm. Median absolute heading discrepancy was 4.6°, with a 95th percentile of 22.0°. The largest position discrepancy was 46.5 mm. Endpoint checks do not establish whole-path accuracy. See [endpoint details](endpoints.csv) and [accuracy curves](accuracy.png).

A recipient counts as arrived when its estimated distance from its assigned target is at most 280 mm and the controller reports confidence. Geometry alone agreed on 233/234 tolerance decisions. Combining video geometry with logged confidence yielded 61 arrivals versus 62 from the logs in the same 39 runs. [Disagreements](disagreements.csv) are retained at the original threshold.

- RS 910010, recipient 5 measured 284.5 mm from target in the video and 278.39 mm in the log.

The [nine complete matched blocks](paired.csv) use four recordings per seed. Rotation minus persistence changed confident arrival by +29.6 percentage points for a single cue and -22.2 points for uncertain evidence using video positions. The difference of these effects was +51.9 points versus +51.9 from the logs for those same blocks. These measurements share controller confidence and the same hardware trials. Keep the [40-log analysis](../../hardware_40/) as the primary result. The paired table gives differences in recipient counts out of six.

## Contact timing and motion

Across all 40 observed tours the [detector](episodes.csv) found 1,520 proximity episodes. Of the 1,520 logged episodes, 1,520 matched one-to-one by pair within one nominal second and 1,450 within half a second. Among complete recordings the counts were 1,482 and 1,412 out of 1,482. Matching uses a 46 cm entry distance, 54 cm rearming distance and 0.30 s dwell. See [unmatched logged events](misses.csv) and [threshold sensitivity](sensitivity.csv).

[Scheduled dwell windows](visits.csv) were supported in 1,440/1,440 visits including 480/480 selected cue opportunities. 1,440 visits passed under all three shifts (−0.30, 0 and +0.30 s). Logged visit times define these windows. The episode detector instead finds events from positions alone. The [edge table](edges.csv) distinguishes physical proximity from the subset of visits carrying software cues.

For the 60 within-seed pairs, the median of the pairwise median beacon separations between trajectories was 118.6 mm at the same nominal time and 14.2 mm after aligning to logged tour stages. For recipients these values were 7.7 and 7.8 mm. Stage alignment removes timing differences by construction. [Path comparisons](path_comparisons.csv) cover only the active tours. The smallest estimated distance between visible chassis centers was 0.180 m across observed frames. These estimates cannot certify continuous safety.

![Cue tours by seed and condition](tour_paths.png)

## Timing and tracking limitations

- The camera coefficients in [calibration.json](../results/calibration.json) come from seed 910001. Its original four tracks use leave-one-recording-out fits. All 36 follow-ups use the unchanged four-video fit. This is a fixed-camera evaluation. Tracking and time alignment were adapted after inspecting failure cases.
- At 25 frames/s, initialization is located from the first qualifying eight-robot layout. Long startup retries required extending the original search beyond 80 seconds. We shift the stationary baseline and navigation search for late starts. Complete recordings use departure from the stationary interval to infer trial time, with 0.99 nominal seconds per video second. The video and log clocks are unsynchronized.
- When standard tracking and glare recovery failed, a darker threshold of 65 and, if needed, a 7-pixel morphological opening separated chassis outlines from the border or narrow protrusions. Recovery still requires one candidate within 30 pixels of the previous position. The array named `glare_recovery` flags any such fallback. Checks include consecutive frame numbers, finite positions, reverse nearest-neighbor continuity and agreement with the initial layout.
- **PS 910010** has 5,433 frames (217.32 s). Both the source player and downloaded recording end early. We use a 3.667 s lag from first qualifying layout to start, the rounded median from the four development videos. The track ends at nominal 186.37 s. No navigation positions or endpoint decisions are imputed. In the 35 complete follow-ups, this alternative timing rule differs from onset registration by a median of 0.48 s. [Varying the lag](partial_timing.csv) between 2.5 and 5.0 s yields 2–38 matches at one-second tolerance. Interpret timing in this recording cautiously.

## Data and reproduction

The [first four track files](../results/) and [36 follow-up files](tracks/) share the same NumPy schema, described in the [pipeline guide](../README.md). The [run details](run_details.json) include timing, sampling and distance diagnostics. In each NPZ, use `nominal_s`, `xy_m` and `information_phase` for the estimated controller path. Use `chassis_m` for visible center positions.

Run the following from the parent directory of this report with Python 3.12. The tests, summary and figures need no portal credentials or raw video.

```sh
python -m pip install -r requirements-cohort.txt
python -B -m unittest -v test_pipeline test_cohort
python -B summarize.py
python -B atlas.py
```

To repeat frame extraction, use a fresh copy. Nine recordings are archived in [returned](../../returned/). The [source inventory](sources.csv) lists the other 31 by authenticated Robotarium experiment URL and SHA-256. Save each as `returned/<run>/robotarium_video.mp4` in the dated batch directory alongside its log. Then run `python -B reconstruct_all.py --workers 4` from the pipeline directory, followed by the commands above. This rebuilds the follow-up tracks and merges them with the four original tracks. Use a fresh cache after changing detection settings. The archived raw video subset and the hashes of all 40 recordings are separate from the derived tracks.
