# Temporal Network Atlas v1.1

[Paper](../../manuscript/) · [Supplementary Data 1](../../supplementary_data_1/) · [Dataset versions on Zenodo](https://doi.org/10.5281/zenodo.25033849)

The [permanent DOI](https://doi.org/10.5281/zenodo.25033849) resolves to the latest published version. The release index on Zenodo lists the files for each analysis.

## Choosing files

| Goal | Start with |
| --- | --- |
| Review the ten corrected records | [Corrections](CORRECTIONS.md) and [22-record importer audit](IMPORT_AUDIT.csv) |
| Locate a source or check its terms | [Access instructions](DATA_ACCESS_AND_RECONSTRUCTION.md), [licences](DATA_LICENSES.md), [credits](SOURCE_CREDITS.csv) and [privacy](ANONYMIZATION_POLICY.md) |
| Reproduce the Atlas summary tables | `atlas_v1_expansion.zip` and the [reproduction guide](../REPRODUCIBILITY.md) |
| Check which networks enter each analysis | Supplementary Data 1 sheets 04–05 and 21–25, plus the [coverage audit](../../data/atlas_coverage/) |
| Reconstruct encounters | `atlas_v1_trajectories.zip` and the [trajectory methods](../../experiments/trajectory_robustness/) |

The **5,818,370,433** nonredundant elapsed-time events come from 370 catalogue records across 181 families. Zenodo includes 2,322,784,769 of these events from 60 records. The other 3,495,585,664 events require the original providers. See [record-level coverage](EVENT_COVERAGE.csv) and [additional source credits](ADDITIONAL_CREDITS.csv). Sum `verified_elapsed_contribution` for the current inventory. The historical fields document the earlier counts.

The 387 structural observations have descriptors and UMAP coordinates. Of these, 59 have directly matching event tables in the deposit. An observation may be a sample, a different year or an alternate representation of a catalogue source.

Across all views, 256 event tables cover 253 of 1,537 records. The six base archives supply 134 tables for 133 records. Separate downloads supply 122 more tables for 120 records. The remaining 1,284 include metadata and mirrors. IVS 2025, baboon and Malawi event files remain withheld pending clarification.

The expansion archive includes the 25 workbook tables, the workbook itself, selected historical aggregates and the inputs for reproducing the coverage and consolidated summaries. The [reproduction guide](../REPRODUCIBILITY.md) distinguishes summary checks from rerunning event-level experiments. Use the archive checksum manifest to verify downloads.

The earlier recovery of 41 computational gaps and the later completion of 23 horizon trajectories concern separate analyses. The [184 horizon settings](../../data/atlas_coverage/attempts.csv) comprise 50 retained measurements, 86 additions and 48 settings without sufficient support.
