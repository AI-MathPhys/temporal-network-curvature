# Which encounters count?

This supplement tests how a choice of encounter rule changes response predictions on the **same** recordings. See [findings](FINDINGS.md), [protocol](PROTOCOL.md), [provenance and rights](SOURCES.md) and [verification](VALIDATION.md). The data below are outside the primary Atlas inventory. Alternative rules reuse observations. Do not sum their event counts.

The [flight proximity extension](proximity/README.md) uses a separate 4TU release of OpenSky trajectories from the same date. It has its own download option, dependency, work directory and checks. The default commands below reproduce the original analyses.

## Reproduction

Use Python 3.12 with NumPy, pandas, SciPy, Numba, scikit-learn, threadpoolctl and Matplotlib. Run inside this directory of the full repository so that the original Atlas toolkit and strict-time kernels are importable. In these commands `inputs` and `work` stand for paths **outside** the checkout. The download needs curl, about 23.2 GiB for the default selection and network access. Read the [source terms](SOURCES.md) including the OpenSky licence before downloading. Omit `flights` if not authorized. Chemistry is optional and used only in the inventory.

```sh
python recover.py inputs --include fish cells flights chemistry
python recover.py inputs --check --include fish cells flights chemistry
python test_trajectory.py
python tracks.py inputs work fish --workers 3
python tracks.py inputs work cells
python coordination.py inputs work
python censoring.py work
python flights.py inputs work
python verify.py --work work
python figure.py work/results figS12_encounter_definitions.pdf
```

The full check recounts directed routes from local timestamps and compares every regenerated CSV and JSON result with the published tables. Use a separate work directory so the published files remain an independent reference. For an optional catalogue check, install h5py and run `python verify.py --chemistry inputs/raw/Chemical_reaction_systems/transition1x/Transition1x.h5`. This checks configuration shapes and split membership without treating optimization steps as a clock.

The [active-particle extension](particles/README.md) recovers all six Dryad files from Zenodo via `recover.py inputs --include particles`. Use a separate work directory for the 28 recordings. The historical OpenSky hourly states remain unavailable in full. Check separately obtained original state files with `recover.py inputs --check --include states`. The flight analyses use the sources linked above.

For a small offline check without raw data, run `python verify.py` against the tables committed here. The figure can also be rebuilt with `python figure.py results figS12_encounter_definitions.pdf`. The environment used NumPy 2.5.1, pandas 3.0.5, SciPy 1.18.1, Numba 0.67.0, scikit-learn 1.9.0 and Matplotlib 3.11.1.

The exploratory cell coordination check measures the cosine between two nuclei's displacement vectors over the 20 minutes up to onset and over the 20 minutes following confirmation. It excludes missing endpoints and zero-length vectors, averages episodes within each file, then averages files by cell line. The matched table restricts to files with evaluable bouts at all three radii and uses 1,000 paired file resamples. This additional descriptive analysis was developed after the primary analysis. Encounter selection, confinement and regression to the mean can all contribute.

## How to read the outputs

The post hoc censoring check repeats the primary-window calculations with both ends required or with every observed fragment counted. These two stress tests measure sensitivity to missing positions. Neither reconstructs movement during a tracking gap.

* **Local only.** Under `work/{fish,cells}/<unit>/`, `events.csv.gz` stores view, local zero-based pair indices a and b, onset start, confirmed (first qualifying sample), exclusive stop, left and right censoring and duration in seconds for fish or minutes for cells. Recording files retain the original ID mapping in the ids field. Right-censored durations are observed spans. Files with no bouts remain in the cohort. `response.csv.gz` holds per-subject forecast rows. `work/legs.npz` stores airport indices and codes and both observation times in seconds after UTC midnight. All raw data, individual forecast rows and flight events stay out of Git.
* **Summary tables.** Each folder contains `features.csv` (the toolkit's incidence-based timing and structural descriptors, including undirected airport co-participation, with separate distinct edge counts). The toolkit requires 20 events and positive span. Missing values are unsupported diagnostics. Direction is retained in the airport spectra and cascades. Biological features include observed onsets over the entire record. `sensitivity.csv` and `spectra.csv` use complete disjoint windows. Width is seconds for fish and flights, minutes for cells. The count unit is a recording, window and pair. For symmetric pairs we count once. The first column of a rank curve is the fraction of encounters beyond rank one.
* **Comparisons.** View and reference dominance mean larger tails at all tested ranks with at least one strict inequality. The reference is primary for reconstruction comparisons, shuffled for spreading comparisons. Exact empirical comparisons use the complete rank range and numerical tolerance 1e-12. The capacity gap is the view minus reference efficiency for the maximizing clipped response. Single-hit totals sum 1 − 0.8^c over pair-windows, efficiency divides by encounter volume. These are model predictions. The percentile intervals use 1,000 paired resamples of track files. They describe dispersion of this finite-sample statistic, without a simultaneous ordering guarantee.
* **Motion.** The two biological folders include a recording inventory, out-of-fold mean losses and relative held-out MSE reductions. Positive means improvement. All models use standardized training predictors, fixed ridge penalty 10, predictions clipped to the outcome range and identical test rows. No encounter definition is selected by validation. The baseline includes location, lagged displacement, speed, turn, relative time and experimental state. The continuous model adds current nearest and farthest distances, log nearest distance, lagged distance and fish bearing where relevant. Each full model adds any encounter, count and 1 − 0.8^count. The any-only comparison tests additional recurrence information. Only the focal individual's observed confirmed onsets in the history window count. Missing history may suppress counts. GroupKFold keeps each pair recording intact and groups cell files sharing a line and first filename number. Groups with no eligible forecast rows have no test loss. Intervals resample these groups with losses fixed, without refitting.
* **Flight sensitivity.** The columns in `audit.json` give sequential filter sizes. `spreading.csv` compares native to five timestamp permutations at identical origins and starts, with 64 Monte Carlo draws per source-window and stream. Shift is mean final SI size including the seed, native minus reference. The Monte Carlo standard error conditions on reference draws and the fixed design. Bounds are differences of the corresponding averaged two-hop lower and multihop upper bounds. The first reversal in `agreement.csv` is log-interpolated from point estimates. `matched.csv` compares the native clocks directly in those source-windows. The day is one observation. Overlapping windows, reused sources and the alternative clocks are not independent replicates.
