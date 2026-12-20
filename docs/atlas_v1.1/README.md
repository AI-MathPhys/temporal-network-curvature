# Temporal Network Atlas v1.1

[Paper](../../manuscript/) · [Supplementary Data 1](../../supplementary_data_1/) · [Dataset versions on Zenodo](https://doi.org/10.5281/zenodo.25033849)

This guide describes the corrected v1.1 package. Check the version on Zenodo when downloading. The [v1.0 record](https://doi.org/10.5281/zenodo.25033850) preserves the original files.

## Choosing files

| Goal | Start with |
| --- | --- |
| Review the ten corrected records | [Corrections](CORRECTIONS.md) and [22-record importer audit](IMPORT_AUDIT.csv) |
| Locate a source or check its terms | [Access instructions](DATA_ACCESS_AND_RECONSTRUCTION.md), [licences](DATA_LICENSES.md), [credits](SOURCE_CREDITS.csv) and [privacy](ANONYMIZATION_POLICY.md) |
| Reproduce the Atlas summary tables | `atlas_v1_expansion.zip` and the [matching analysis revision](https://github.com/AI-MathPhys/temporal-network-curvature/tree/76004df6f32a23e4af7be2a522842a7bc7d9f9c7) |
| Check which networks enter each analysis | Supplementary Data 1 sheets 04–05 and 21–25, plus the [coverage audit](../../data/atlas_coverage/) |
| Reconstruct encounters | `atlas_v1_trajectories.zip` and the [trajectory methods](../../experiments/trajectory_robustness/) |

The base catalogue has 1,537 records. The six event archives contain 134 files for 133 catalogue records because one school dataset has separate years. The other 1,404 records are listed in the access manifest. IVS 2025, baboon and Malawi event files remain withheld pending clarification.

The expansion archive includes the 25 workbook tables, the workbook itself, selected historical aggregates and the inputs for reproducing the coverage and consolidated summaries. The [reproduction guide](../REPRODUCIBILITY.md) distinguishes summary checks from rerunning event-level experiments. Use the archive checksum manifest to verify downloads.

The earlier recovery of 41 computational gaps and the later completion of 23 horizon trajectories concern separate analyses. The [184 horizon settings](../../data/atlas_coverage/attempts.csv) comprise 50 retained measurements, 86 additions and 48 settings without sufficient support.
