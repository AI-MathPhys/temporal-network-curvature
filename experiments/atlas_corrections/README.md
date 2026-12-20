# Reproduce the v1.3 correction

[Release notes](../../docs/atlas_v1.3/) · [Manual figure guide](../../docs/atlas_v1.3/FIGURE_UPDATES.md) · [Supplementary Data 1](../../supplementary_data_1/)

## Checks from public files

From the repository root, with Python 3.12, NumPy, SciPy, pandas and PyArrow installed, run

```sh
python experiments/atlas_corrections/validate.py
python experiments/atlas_coverage/validate_public.py
cd supplementary_data_1
python validate.py
cd ..
```

The first two commands check the inventory, cohorts, family weights, prediction, joins, timing denominators and recovered horizons. The last checks the Excel workbook. To regenerate the seven CSV inputs for the figures, run `python scripts/atlas_figure_inputs.py`. This draws no graphics. Use the UMAP archive from the [Atlas deposit](https://doi.org/10.5281/zenodo.25033849) and its refit.py to check the embedding independently.

## Rebuild the five analyses from authorized source inputs

Use a separate working copy. Install the dependencies of the [expansion pipeline](../atlas_expansion/) and the reconstruction kit. Keep private event streams and work directories outside Git. Disable Python optimization so the scientific assertions run. Set PYTHONHASHSEED to 20261212 **before** starting Python. Set OPENBLAS_NUM_THREADS and OMP_NUM_THREADS to 1 and NUMBA_NUM_THREADS to 2. The independent UMAP verification uses one thread.

1. Obtain the files identified in the v1.3 reconstruction kit and follow its README. The kit checks historical counts and produces corrected.npz alongside the historical reconstruction. For pre-existing historical arrays use clocks.py RECORD ORIGINAL.npz CORRECTED.npz. Mangal also requires --mangal-interactions indexed-interactions.parquet from the pinned source. A second conversion is rejected. The released projections of Mangal, GloBI and taxi events already use seconds.
2. Run `python experiments/atlas_corrections/evaluate_revision.py RECORD CORRECTED.npz PRIVATE/results/SHORT_NAME` once per record. Use a fresh directory for each of rescan:mangal-repository, rescan:globi-repository, nyctlc:trip-records, citibike:trip-histories and rescan:zenodo-bluesky-v3. Pass the full NPZ to the pipeline, which applies its own event caps and exclusion rules. Only reuse individual output files when resuming a run with identical inputs and software.
3. For the distinct 165-stream analyses and the propensity sweeps run `python experiments/atlas_corrections/mangal_secondary.py MANGAL_CORRECTED.npz PRIVATE/results/MANGAL_SHORT_NAME` using the same Mangal destination.
4. If running from a Zenodo download, copy the kit’s reconstruction_17.csv into docs/atlas_v1.3/ before the next step. To reproduce the historical-to-current transition, start from the current **code** with the pre-correction data and supplementary CSVs from [007dcb6](https://github.com/AI-MathPhys/temporal-network-curvature/tree/007dcb6). Retain the current docs/atlas_v1.3 access files. This step writes tables in place. Run the following once, in sequence, in that isolated checkout.

```sh
python experiments/atlas_corrections/integrate.py PRIVATE/results
python experiments/atlas_corrections/refresh.py PRIVATE/results
python experiments/atlas_corrections/workbook_access.py
python experiments/atlas_corrections/record_spans.py
python scripts/atlas_figure_inputs.py
```

5. Regenerate the workbook from the resulting annotated CSVs following its [README](../../supplementary_data_1/). Compare the results against a separate checkout of v1.3. A new UMAP fit can differ by floating-point roundoff. Use the archived versions and tolerance. The prediction model that uses consensus regions refits them in each training fold.

## Analysis conventions

For a scale-only stream, run `python experiments/atlas_corrections/paired_clocks.py RECORD HISTORICAL.npz CORRECTED.npz`. It compares every non-time member except the changed metadata, all starts and ends, the sign of every successive time difference and every eligible individual’s normalized gaps in the analysis block. The [paired results](../../docs/atlas_v1.3/paired_clocks.csv) cover 3,639 eligible individuals. The largest normalized-gap difference is below 3.5 × 10⁻⁹. The 500-entity subsamples in earlier fits used process-dependent hashes. Retaining the original estimates for scale-only records avoids changing those draws. Independent fresh draws can give different sample medians.

The integration script checks each eligible scalar-rescaled simulation against its original reference and checks each eligible ladder estimate. Uniform rescaling preserves relative times and the individual Weibull shape fits. The four scale-only sources retain the original subsample for the family individual-clock comparison. The pooled Mangal source is instead rebuilt from the dated observations, with the taxon IDs compacted again after filtering. Excluding 381 self contacts from the 131,843 dated interactions leaves 131,462 contacts in its propagation block. No artificial date is assigned to missing records.

For response control, prepare_blocks.py accepts either the original input identified by sources.csv or the v1.3 corrected array. It detects the revision in metadata_json, skips a second conversion and records the exclusions already made upstream. Use a fresh RC_WORK directory for the corrected inputs. The companion response-control experiment retains its own historical reference labels and frozen evaluation schedules.

The canonical results are in data/atlas_consolidated, data/atlas_coverage and data/atlas_expansion/refit_*. The original 381-network residual summaries, earlier reference cohorts, review snapshots and historical JSON logs retain their original scope. Their estimates are unsuitable as substitutes for the 354-network refit or the 387-network map.
