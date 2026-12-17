# TNC Experiment B1 · Robotarium capacity crossover

**All 40 jobs were submitted on 17 December 2026.** The dashboard confirmed
40 distinct IDs in [submissions.csv](submissions.csv). This is a submission
record only. No physical results are included in this snapshot. Do not resubmit the batch.

## Design

Each of ten seeds (930001–930010) defines one matched block with four jobs. Two beacons
visit six recipients on six tours. The same 36 paired proximity events are required
in every job. At each selected visit a software offer is enabled by a measured dwell
within 46 cm, with the beacon within 2.5 cm of its waypoint. Each beacon makes one
offer per tour. The two schedules allocate those 12 offers differently. The geometry
and commanded tour are held fixed across arms within a block. Seeds vary robot IDs,
the choice of recipient lanes and the offer order. Only the two capacities below
are tested. This scales the four-recipient illustration to the existing eight-robot layout.

| Schedule | Sorted offers per recipient | K = 1 | K = 2 |
| --- | --- | ---: | ---: |
| A | 4, 4, 1, 1, 1, 1 | 6 | 8 |
| B | 3, 3, 2, 2, 2, 0 | 5 | 10 |

The table gives exact accepted totals from summing min(offers, K) across recipients.
Both rules have diminishing returns. **Primary measurement** is the number of completed
shuttles by the fixed deadline, observed from robot poses. Each task requires a
checkpoint 45 cm inward along its own lane and a return to home. Each required
location (initial home, then checkpoint and home for each task) needs 11 consecutive
samples within 5 cm spanning 0.330 nominal seconds. The information phase lasts
7273 ticks, followed by 1819 ticks for shuttles. Each tick represents 0.033 s.
These are control intervals. Hardware wall time can differ. Each run explicitly stops.

This is a controlled test of whether the programmed capacity crossover survives
physical execution. With ample time and separate lanes, perfect execution gives
the acceptance table by design. Offers are virtual. The experiment does not infer a
natural response law, manipulate radio traffic or test adaptive movement policies.

## Local validation

All 40 exact scripts passed the official Python simulator with full initialization,
no simulator warnings or errors, and a verified stop. All 10 matched quartets had
identical poses through the task start, controls and goals during the offer phase
within each quartet. Trace replay independently checked contact windows, separation,
acceptance, checkpoint and return dwells, and final scores. All 1,440 visits,
480 offers and 290 accepted tasks were accounted for. All 290 tasks finished.
Simulated total time ranged from 326.370 to 356.268 s including placement. Tours
finished by 148.962 s of the 240.009 s window. Last return occurred by 13.134 s
of the 60.027 s task window. Minimum robot centre distances were 0.262 m during
initialization and 0.357 m subsequently, above the simulator collision distance
of 0.135 m. Peak commanded wheel rim speed after initialization was 0.1801 m/s.

The simulator gave A minus B of +1 at K=1 and −2 at K=2 in every block. The
interaction was +3 tasks. Zero variation across simulated contrasts provides no
estimate of physical uncertainty. See [summary](summary.json), [records](validation.csv)
and [matched scores](paired.csv). The [plan](plan.json) fixes the scripts, predictions,
queue and analysis. Its SHA-256 is
`95358bc1e82ddc359db6346241fc984f0a01dbc17e3353dc9eabfa8749146ed6`.

## Submission record and retrieval

1. The jobs were submitted in [queue.csv](queue.csv) order. Each row specifies one
   standalone Python file in scripts/, 8 robots, 600 seconds including setup,
   title and description.
2. All jobs were queued together without waiting for the first four results.
   Check log retrieval, measurement integrity, safety diagnostics and timing
   as results arrive. Include the first four in the analysis.
3. Keep the experiment ID, submitted file, logs, any returned files and video per job
   separate from work/ (reserved for simulation). The log should contain exactly one
   TNCB_RESULT record. Check any middleware messages as well. Run
   `python replay.py path/to/log.txt --name tncb_B_k2_930001` with the corresponding
   planned name. Append `--trace path/to/trace.npz` if available. The full NPZ may
   remain unavailable on hardware. Log-only mode checks the recorded events and
   their internal consistency. Independent remeasurement requires positions or video.
4. Account for all submitted trials, including missing logs and protocol failures.
   A missing measurement stays missing. Flag any replay failure for review and
   retain the raw data. A valid completed tour with zero completed shuttles scores
   zero. Incomplete cycles earn zero. Do not substitute accepted tasks. Report
   individual failures and incomplete blocks separately. Compute A1−B1 and A2−B2
   within complete blocks and their difference. Check both predicted directions.
   Bootstrap complete blocks together 10,000 times with seed 92017 as specified in
   plan.json. Report hardware results separately from simulations.

## Reproduction

Use a clean Python 3.12 environment (tested with 3.12.10). From this directory run

```
python -m pip install -r requirements-validation.txt
python build.py
python validate.py
python audit.py
python -m pytest -q test_capacity.py
```

The local simulator is v2.1.0 at the commit in requirements-validation.txt.
Use a fresh copy for reproduction. Validation replaces local simulator outputs.
The [work directory](work/) contains all 40 simulator traces, stdout logs,
per-run measurements and observer reports. To audit the archived traces directly,
skip validate.py. The submission records are separate in [submissions.csv](submissions.csv).
The 16 regression checks include interrupted contact, missing return, no motion,
overcounting, incorrect assignments and damaged logs. No credentials are required
for local simulation.
