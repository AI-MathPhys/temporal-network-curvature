# Synchronized flight proximity

The geometry of a recorded encounter depends on when it ends. Removing the 20% exit margin changed the number of pairs with observed starts from 553 to 556. Within one-hour bins the number of onsets beyond the first for the same pair rose from 26 to 70. The maximum change in rank tail was 0.06538, larger than when the entry radius was changed from 25 km to 10 or 50 km. The same ordering holds in 30- and 120-minute bins.

## What the data represent

We could not recover the full global OpenSky day. Instead we used a separately released, selected sample of OpenSky flight tracks associated with Europe for **27 June 2022 UTC**. The [EUROCONTROL PRC 2024 Data Challenge dataset](https://doi.org/10.4121/8cb8484b-dbe7-4750-8b87-a5b1dbc621b4) by Junzi Sun, Enrico Spinielli, Xavier Olive and Martin Strohmeier is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See also [Spinielli et al. (2025)](https://doi.org/10.59490/joas.2025.8252) and the [trajectory field definitions](https://prc-data-challenge.netlify.app/data.html). We filtered these observations, converted reported altitude in feet to metres for three-dimensional distances, and derived pair episodes and aggregate statistics. No raw tracks are included.

The daily file contains 22,251,812 rows, including positions outside the nominal day. Only 1,794 of 3,329 trajectory IDs joined to the released flight list. Of 1,707 eligible listed same-day flights, 1,705 had tracks. We excluded unmatched identifiers instead of inferring identities. The analysis has 918,564 filtered flight observations at 8,420 distinct ten-second grid times. See the [selection and measurement rules](PROTOCOL.md) and [coverage counts](results/audit.json). Nodes are flights. The different selection, units and observation times preclude pairing these records one-to-one with the separate [airport analysis](../FINDINGS.md). These views share OpenSky provenance and do not supply independent Atlas evidence.

## Findings

The primary rule requires at most 25 km in three dimensions, vertical difference at most 2,000 ft and at least 30 s elapsed. Of 928 confirmed bouts, 337 had unknown starts. The 591 observed starts involved 667 flights, 553 distinct pairs and 565 occupied pair-hours. Of those starts, 154 had an unobserved end. There is no per-position uncertainty or age field. The screens below illustrate sensitivity to these limitations.

| Rule | Observed starts | Pairs | Maximum tail gap | Efficiency | Total yield |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10 km | 119 | 114 | 0.01878 | 0.19899 | 23.68 |
| 25 km | 591 | 553 | 0 | 0.19808 | 117.06 |
| 50 km | 1,753 | 1,620 | 0.00735 | 0.19760 | 346.39 |
| No exit margin | 640 | 556 | 0.06538 | 0.19379 | 124.03 |
| Motion since preceding second required | 404 | 375 | 0.01046 | 0.19736 | 79.73 |
| Both ends observed | 437 | 433 | 0.03713 | 0.19973 | 87.28 |

These are one-hour bins. Yield and efficiency use single-hit probability 0.2. Differences in event volume dominate differences in that particular efficiency. The largest difference over normalized concave responses between the primary and no-margin rules is attained by clipping at one encounter. The exact difference in repeated fractions is 70/640 − 26/591. All comparisons use one selected day. These counts cannot measure collision risk, safe separation, physical interaction or communication.

## Reproduction and validation

From the parent directory, install the same dependencies as for the other analyses plus PyArrow (tested with 25.0.1). Use external input and work directories. Only the three additional PRC files are needed, about 1.09 GiB. The README, daily Parquet file and flight list passed 4TU's MD5 checks at acquisition. The [manifest](../sources.csv) supplies their sizes and SHA-256 digests.

```sh
python recover.py inputs --include prc
python recover.py inputs --check --include prc
python test_proximity.py
python proximity.py inputs work
python verify_proximity.py --work work --inputs inputs
```

Run `python verify_proximity.py` alone for a small public table check. With local inputs, the verification separately enumerates all 65,646,074 synchronized primary pair observations and detects contiguous runs without the search tree or shared episode kernel. Both routes agreed on all 928 bouts, their boundaries, confirmation times and censoring. Two full reconstructions reproduced the same decompressed event records and four aggregate files.

* [Features](results/features.csv) include the observation denominators, active flights, undirected structural summaries and censoring. A pair contributes one observation per synchronized time when both flights pass the filters.
* [Sensitivity](results/sensitivity.csv) and [spectra](results/spectra.csv) cover 15 rules including the primary and complete-bout subset, each at three window widths in seconds. `fresh_0` retains the ten-second motion filter only. `exit_1.0` removes the exit margin. `span_0` permits a single sample.
* Local `work/proximity/events.csv.gz` contains zero-based flight indices, onset, confirmation, exclusive stop and observed duration in seconds, and left and right censoring. `flight_ids.npy` maps these indices to the PRC list. The complete-bout check filters primary rows. Counts for the other views exclude left-censored rows. Both files stay outside Git.
