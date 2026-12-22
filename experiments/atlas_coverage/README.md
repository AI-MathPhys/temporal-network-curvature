# Reproduction and data dictionary

Run from `experiments/atlas_coverage` in the public repository. The original tables are preserved at [58513d3](https://github.com/AI-MathPhys/temporal-network-curvature/tree/58513d338bc3c6d5a379e0f8608331ff2f7e7d4c). Use the updated checkout for the horizon overlay. The tested environment used Python 3.12, NumPy 2.5.1, pandas 3.0.5, SciPy 1.18.1, scikit-learn 1.9.0, Numba 0.67.0 and PyArrow 25.0.1. Set PYTHONHASHSEED=0, OPENBLAS_NUM_THREADS=1 and OMP_NUM_THREADS=1 before starting Python.

## Rebuild the horizon results

Only the 23 rows with `reason=timeout_during_ladder` in the frozen Stage 5 table are eligible for this recovery. The original status combines wall-clock and pair-operation stops. Use the same STORE described below and a separate, private HORIZON_WORK directory for the raw arrays and SQLite ledgers. These must never be committed. Additional runtime requirements are psutil and the repository dependencies. The CPU and memory cost depends on group sizes. Reduce workers for machines with less RAM.

```sh
python horizons.py STORE HORIZON_WORK --prep --workers 2
python horizons.py STORE HORIZON_WORK --workers 4
python verify_recovery.py HORIZON_WORK
python finish_horizons.py HORIZON_WORK EMPTY_RESULTS
```

A restart with unchanged inputs and settings reuses completed measurements and individual pair checkpoints. Use one forward run per setting. The optional `python prefill.py HORIZON_WORK 2` precomputes independent initial draws in reverse order while the forward run is active. The forward pass computes the original adaptive stopping criterion and order of aggregation. Do not reuse checkpoints for a changed block, code version or draw schedule. The block digest covers the contiguous time, offset and participant arrays in that order. The optional switches `--middle`, `--middle-arrivals` and `--sap` restrict precomputation to selected window indices for scheduling. They never change which source draws enter a measurement.

The procedure preserves all 50 previously measured settings. It uses the archived 150,000- or 400,000-event block choice and reconstructs the small-shard loader path when the packed copy uses uncompressed ZIP members. The original Stage 5 span test requires at least 1.02 times the horizon. Matching uses up to 20 windows, a minimum of four, six source draws, three timestamp shuffles, strict time ordering, transmission probability 0.2 and seed 20261212. Initial native draws per pair are 15 and the maximum is 45. The original allocation and adaptive rules apply separately to shuffled draws. Earlier results from the primary spreading experiment at ten mean gaps have a different simulation budget and are never substituted into the ladder.

The original 45-second condition and 180-second network limits are replaced by restartable four-hour work slices per setting. The per-draw operation guard was increased from 50 million to one billion and then two billion for large windows. The reproduction default uses the higher guard throughout. A guard stops an incomplete calculation without providing a truncated measurement. The recovery uses the existing compact dense and sparse strict-time routines. The two archived-cell comparisons in verify_recovery.py matched 18 metrics within 3e-12 absolute error. Across 32 source draws from four real networks the largest kernel difference was below 2e-11. This is empirical numerical validation for these inputs.

The reducer writes attempts, horizon_recovery, recovered_crossovers and additional_curves in both CSV and Parquet. A private `--preview` can mark unfinished cells as pending. Only the complete reduction is suitable for publication. Use these eight files in `data/atlas_coverage`. Keep the input tables immutable. The [paper table builder](../atlas_expansion/paper_tables.py) replaces only the 23 status rows and appends only new measurements. After rebuilding the [supplement](../../supplementary_data_1/), regenerate the 19 tables below using its updated eligibility flags. Run `python ../../scripts/atlas_figure_inputs.py` and `python validate_public.py` after regenerating the consolidated tables. The figure input command writes CSVs only.

## Rebuild the 19 propensity and population tables without event files

```
python summarize.py ../../data/atlas_coverage EMPTY_OUTPUT_DIRECTORY
```

Inputs are folds.csv, scores.csv and prefix.csv from the audit together with the repository data and supplementary_data_1 CSVs. Use distinct input and output directories. The rebuild was checked against all 19 CSV tables, with numeric tolerances of 1e-12.

## Recompute from licensed source arrays

Consult the [access guide](../../docs/atlas_v1.3/) to locate the event archives. STORE contains the verified NPZ shards or their NPZ.ZST equivalents, named as in atlas381_eligibility.csv. ARRAYS contains the eight updated reference NPZs named by stream in data/atlas_expansion/propensity_selected.csv. Use a new, empty WORK directory for each run. Staged jobs reuse cached per-record files. Use the archived filenames, including rescan-global-fishing-watch-events.npz.zst. Allow temporary disk space for decompression and RAM for large records. Worker counts may be reduced.

```
python support.py STORE ARRAYS WORK --all --workers 2
python verify.py STORE ARRAYS WORK
python score.py STORE ARRAYS WORK --all --workers 2
python check.py STORE ARRAYS WORK
python summarize.py WORK EMPTY_OUTPUT_DIRECTORY
```

Check for 387 successful support records and no check_tail flags. The prefix pass processed 260 full inputs, verified 119 ordered heads against the remaining timestamps and used full time ranks for eight large records. One of those, Global Fishing Watch, has earlier events later in the archive and singleton records. The corrected selection matched on an independent reload, with 199,499 valid interactions and 218 scored rolling timestamps. Exact-rank handling for unordered two-participant streams and ZIP64 streaming for six large archives are specific to this release. The scripts do not assume later releases share these layouts.

Reference parity on two synthetic dyadic streams, one mixed-order synthetic stream and three real streams checked counts and timestamp-balanced mean contrasts under matching splits and without thinning. The three real comparisons used a dryad competition cohort, heavy-clay LSS and Afrikaans Wiktionary. Maximum absolute discrepancy in those tests was below 4 × 10⁻¹⁵. Parity at matching settings does not imply equivalence between the new and original designs.

## Files

- **exclusion_review.csv** gives 210 readable decisions. **exclusions.csv**, **additions.csv** and **ledger.csv** give full detail on exclusions, repeated-support additions and all 387 networks. Use primary_propensity and rolling_conservative for inclusion. Original score columns can contain estimates below threshold. Do not count them as qualified. The original reason column concatenates failed criteria. The rolling_reason column includes the extra period requirement.
- **family_ledger.csv** includes 289 registry families. Zero eligible networks does not rule out separate timing data. **coverage.csv** gives sample sizes, overlaps and unweighted medians. New and dropped counts always use the original propensity panel as reference. The **by_** tables give grouped counts. Family counts can overlap across strata.
- **folds.csv** contains two single tests and five rolling tests per network. Offsets are zero-based with exclusive ends. The training block ends at train, initialization ends at start, test ends at end. An empty test has zero exposures. Source_n counts original events, n counts usable interactions in the selected prefix. **prefix.csv** reports the time-selection check. **historical_sweeps.csv** contains 2,474 legacy and refreshed reference configurations.
- **scores.csv** has 231 pooled rolling estimates and 24 extra single-split estimates for original exclusions. Use rolling_conservative only with panel equal to rolling. Positive mean indicates higher timestamp-balanced conditional log likelihood for the multiplicative model. The bootstrap uses 2,000 resamples of timestamps or of up to 20 contiguous chunks of scored times. The latter uses chunk means. Intervals crossing zero are inconclusive. Values within 1e-12 of zero at the deciding endpoint are treated as inconclusive in the new scores.
- **classifications.csv** has family-weighted proportions and raw network counts. The lo and hi columns are the 2.5th and 97.5th percentiles for the multiplicative share over 4,000 resamples of family fractions. **overlap_transitions.csv** uses original labels as rows. **matched_results.csv** and **matched_descriptors.csv** give population checks. Ordering uses dominance across all ranks at ten mean gaps. Certificates and opposite counts are network-level values.

The rolling comparison is retrospective. The primary propensity registry and original Atlas inputs remain unchanged. See the [coverage report](../../data/atlas_coverage/) for the selection analysis.
