# Temporal Network Atlas

[Atlas on Zenodo](https://doi.org/10.5281/zenodo.25033849) · [Supplementary Data 1](../../supplementary_data_1/) · [Analysis tables](../../data/atlas_consolidated/) · [Reproducibility guide](../REPRODUCIBILITY.md)

## Find a dataset

1. Look up the study in [Supplementary Data 1](../../supplementary_data_1/). The catalogue and four external benchmarks cover 1,541 records. The [eligibility table](../../supplementary_data_1/analysis_eligibility.csv) explains which network observations enter each analysis.
2. Find its `record_id` in [event coverage](EVENT_COVERAGE.csv). Use the [download index](RELEASE_INDEX.md) to match archive names to files on Zenodo. Check the member, clock and access fields. Use the [inventory](../../data/atlas_expansion/inventory.csv) when counting nonredundant elapsed-time events.
3. Read the [source terms](DATA_LICENSES.md), [privacy guidance](ANONYMIZATION_POLICY.md) and [access instructions](DATA_ACCESS_AND_RECONSTRUCTION.md) before using or sharing any data.

## What the deposit covers

| Elapsed-time records | Records | Events |
| --- | ---: | ---: |
| Deposited files or verified equivalents | 114 | 2,577,453,259 |
| Original provider inputs required | 256 | 3,240,903,028 |
| Total | 370 | 5,818,356,287 |

The 302 physical tables include overlapping representations. Summing file lengths double-counts observations. The paper characterizes **387 networks from 174 families**. Its [coverage audit](../../data/atlas_coverage/) gives the sample for each statistical comparison.

## Credits and verification

- Keep the source credits with the files you use. The [base streams](SOURCE_CREDITS.csv), [additional files](ADDITIONAL_CREDITS.csv) and [event projections](PROJECTION_CREDITS.csv) have separate credit tables.
- The [redistribution audit](REDISTRIBUTION_AUDIT.csv) documents 310 decisions. The [offline reconstruction kit](reconstruction.zip) and [verification table](verification.csv) cover all 310 recipes. Input hashes identify the files tested. Only providers can determine whether those inputs remain available.
- See the [import checks](IMPORT_AUDIT.csv), [paired clock measurements](paired_clocks.csv), [source reconstruction checks](reconstruction_17.csv) and [Global Fishing Watch array checks](gfw_array_check.csv) for source-level validation.
