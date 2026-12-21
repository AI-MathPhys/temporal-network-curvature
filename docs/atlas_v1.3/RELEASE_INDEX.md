# Temporal Network Atlas v1.3.1 | Deposit guide

Use the [permanent Atlas DOI](https://doi.org/10.5281/zenodo.25033849) to find all versions. Cite the specific version used in a reproduction.

## Manuscript and figures

In atlas_v1_analysis_and_experiments.zip, open manuscript/Temporal_Network_Curvature_manuscript.pdf for the 106-page paper and Supplementary Information A–G. The 24 standalone PDFs are listed in figures/manifest.csv with page numbers and SHA-256 checksums. The underlying Atlas tables and Supplementary Data 1 are unchanged from v1.3.0.

## Event coverage

| Population | Records | Elapsed-time rows |
|---|---:|---:|
| Directly covered in v1.1 | 60 | 2,322,784,769 |
| Additional direct files | 46 | 225,779,177 |
| Newly verified equivalents | 8 | 28,889,313 |
| Total available without separate provider files | 114 | 2,577,453,259 |
| Provider inputs required | 256 | 3,240,903,028 |
| Total in the v1.3 inventory | 370 | 5,818,356,287 |

The corrected denominator matches the workbook. In EVENT_COVERAGE.csv, deposited_elapsed_contribution plus provider_elapsed_contribution equals verified_elapsed_contribution on every row. The eight equivalent records have zero physical_file_rows. Their content was already in three directly available SocioPatterns records with no independent contribution to this denominator. Counting those files twice would inflate physical storage and scientific coverage.

The verified total already excludes 14,146 undated Mangal interactions. after_mangal_date_check is retained as a compatibility column. v13_clock_note describes the corrected clocks. The v12 fields and paper_elapsed_contribution record earlier releases.

The base archive contains 134 tables for 133 records. The v1.1 additions contain 122 for 120 records. The new projections add 46 for 46 records. All 302 physical tables total 2,986,844,084 rows across 299 records. These totals include overlapping or alternate views. With eight equivalent views, 307 of the 1,537 catalogue records have access paths here. The 1,230 remaining catalogue records include metadata entries and mirrors. EVENT_COVERAGE.csv adds four external records. The reconstruction kit covers the 310 historical provider-side contributors.

The structural sample contains 387 observations. The original deposit matched 59 directly. This version brings direct matches to 98 and supplies six more equivalent views. This mapping establishes access to temporal edges or group membership, without claiming exact identity of all weights, node IDs, metadata, order within ties or the fitted statistics.

## Access files first introduced in v1.2 and retained or revised in v1.3

| Task | File |
|---|---|
| Check each source and its decision | REDISTRIBUTION_AUDIT.csv |
| Identify the archive, licence, source terms, credit and checksum for a new projection | V1_2_CREDITS.csv |
| Reconstruct a source, extract an equivalent, correct a clock or verify a download | atlas_v12_reconstruction.zip |
| 2 projections with 19,848,176 rows | atlas_v12_additional_attribution.zip |
| 10 projections with 60,158,096 rows | atlas_v12_attributed_events.zip |
| 2 projections with 14,859,761 rows | atlas_v12_biotic_events.zip |
| 2 projections with 578,668 rows | atlas_v12_noncommercial_events.zip |
| 3 projections with 6,331,712 rows | atlas_v12_public_source_events.zip |
| 27 projections with 124,002,764 rows | atlas_v12_sharealike_events.zip |

### Other collections and historical notes

Use the root inventory and reconstruction kit in preference to file-access labels embedded in earlier packs. All historical results below refer to their archived inputs.

## Inventory correction

For [the Dryad Byzantine robot-swarm data](https://doi.org/10.5061/dryad.zcrjdfnj3), the catalogue retained an earlier count of 239,631 events and 73,531 nodes. Correcting the delimiter, trial clocks and duplicated runs yielded **147,018 events on 840 nodes**. The published base representation, descriptor table and UMAP inputs already use that corrected representation. The inventory therefore falls by 92,613 events. The rounded total remains **5.82 billion**. This is a separate source from the Robotarium trials.

The verified total includes both the earlier Dryad robot-swarm adjustment (−92,613) and the Mangal adjustment (−14,146). paper_elapsed_contribution preserves the earlier manuscript total of 5,818,463,046. The current sources of record are EVENT_COVERAGE.csv, REDISTRIBUTION_AUDIT.csv, V1_2_CREDITS.csv, ADDITIONAL_CREDITS.csv and the revised workbook.

## Which files to download

| Task | Files and starting point |
|---|---|
| Locate a record or check rights | EVENT_COVERAGE.csv, REDISTRIBUTION_AUDIT.csv, V1_2_CREDITS.csv, ADDITIONAL_CREDITS.csv, SOURCE_CREDITS.csv, DATA_LICENSES.md and the enclosed notices |
| Use the processed Atlas | atlas_v1_catalogue_and_derived_metrics.zip for the corrected historical collection, atlas_v1_expansion.zip for the updated analysis, and Supplementary Data 1 for definitions |
| Reproduce Figure 1d, S2 and S3 | In atlas_v1_umap.zip, use fixed_reference/display_coordinates.csv and project.py for the displayed maps. The root files describe the separate full refit. Use figures/manifest.csv to find the corresponding PDFs in the analysis archive. |
| Reproduce the processing | atlas_v1_processing.zip contains 55 historical modules, source digest lookup, export scripts, a per-network map and count audit. For the expansion parsers and current analyses use atlas_v1_analysis_and_experiments.zip. |
| Read physical event projections | Six atlas_v1_shards archives and the additional files below. Read the source terms first. |
| Read new network studies | atlas_v1_expansion.zip includes summaries, secondary analyses, quantum checks and source decisions. atlas_v1_trajectories.zip covers zebrafish, human cells, light-driven swimmers, airport connectivity and aircraft trajectories. Transition1x is documentation only. |
| Reproduce Figure 4 | In atlas_v1_analysis_and_experiments.zip open START_HERE.md and figure4/. Run python figure4/panels.py from its root. |
| Inspect field results | Same archive under experiments/ and docs/field-experiments.md. atlas_v1_field_measurements.zip provides separate event-level worker measurements. |
| Verify downloads | Check SHA256SUMS.txt using verify_release.py from atlas_v12_reconstruction.zip. |

## Additional event data

* **atlas_v1_event_guide.zip** contains 100 collaboration-game files, the IoT-23 structural sample, satellite conjunctions and DAYPSCI. The game files belong to one study.
* **atlas_v1_ctu_iot23.parquet** contains the full 325,309,946-contact projection. **atlas_v1_google.parquet** contains 47,218,191 machine-task events. Both use integer microsecond offsets. Original identifiers and source attributes are omitted.
* **atlas_v1_public_outputs.zip** contains eight Temporal Graph Benchmark projections under the source terms in CREDITS.csv. **atlas_v1_events_additional.zip** contains six separately packaged noncommercial TGB projections. **atlas_v1_noncommercial_travel.zip** contains 86,581 process events. Commercial users should omit both noncommercial additions and the original BY-NC-SA archive.
* **atlas_v1_solana_success.parquet** and **atlas_v1_solana_failed.parquet** contain 214,567,398 successful and 55,545,780 failed transfer instructions. Slot order is meaningful. Slot differences are not elapsed seconds. Neither file contributes to the elapsed inventory.
* The five new elapsed-time sources contribute 1,116,549,960 events. Only the Google projections are distributed here for this set. Alibaba, MAWI, Nasdaq and RIPE RIS remain provider-side. The clock audit supplies profiles over 32 equal-duration bins, along with the five source counts and the IoT-23 count. Use the original providers for source traces and attributes. Analysis inclusion alone does not establish redistribution rights.

## Biological results

The archived analyses contain the fits and controls for 2,061 workers across 22 Lasius niger colonies, 1,125 Camponotus sanctus exchanges in three colonies, and two great-tit study sites. Side choice covers 2,216 choices by 184 birds. First acquisition covers 158 first solves among 233 birds. The neural study has 61 recordings, 60 mice and 12 laboratories. Eight compact CSVs accompany the panel script. The original model scripts and their detailed CSV and JSON outputs remain under experiments/theory_benchmarks and data.

The archived 2,000-draw joint max-t check covers eight widths and ten surrogate settings at once. For 25-ms jitter it reproduces 0.0097 nats at 2 ms (joint 95% interval 0.0008 to 0.0186) and 0.0075 nats at 5 ms (−0.0008 to 0.0159). Per-setting intervals have a different simultaneous family. Re-estimating from raw animal recordings can require original provider data. See docs/REPRODUCIBILITY.md.

## Physical, wireless and distributed evidence

The paper snapshot contains FIT IoT-LAB experiment files and results, the 40 Robotarium hardware logs, scripts, simulation checks, decoded tracks and encounter analyses. Thirty-nine trajectories are complete and one is partial. The later capacity B1 batch is documented at submission and simulator-validation stage only. No completed B1 hardware outcomes are asserted. Original video files are external. Source locations and checksums are in the Robotarium cohort index and EXTERNAL_MEDIA_AND_LOGS.csv.

The paper snapshot contains the WAN trial summaries, protocols, exclusion indicators, controls and results. The new measurement package contains **141,995,608 timestamped experimental events from 10,224 worker streams** in the two-site diagnostics, 809 shared assignments, 252 transfer assignments, 48 capacity pilot trials and 144 confirmation trials. Event rows include multiple stages of a message. They are separate from the source inventory. Preserve interrupted blocks and deployment distinctions. Peer connection identifiers, machine preflight records and original administration logs are excluded. Five source archive links and hashes are included for independent verification.

The historical base of the analysis snapshot comes from [public commit 7e9d5cea5a1d](https://github.com/AI-MathPhys/temporal-network-curvature/tree/7e9d5cea5a1d2793cdedf6636bb3281df8fd826d). It includes the manuscript PDF, figure files and guide, analysis tables, tests, source code and the paper's underlying experiment directories. The smaller analysis annex includes the same workbook and corrected inventory. Embedded historical readmes describe their own scope. This guide and the top-level coverage files describe the whole deposit.
