# Supplementary Data 1 — Temporal Network Atlas

[Excel workbook](Supplementary_Data_1_Temporal_Network_Atlas.xlsx) · [Field definitions](data_dictionary.csv) · [Analysis tables](../data/atlas_consolidated/)

The catalogue describes 1,537 records from 286 source families at 136 archives. Four external benchmarks bring the crosswalk to 1,541 records, 289 families and 140 sources. The elapsed-time inventory counts 5,818,356,287 nonredundant events. It includes 147,018 Dryad robot-swarm events on 840 nodes and 131,843 dated Mangal events. Slot-indexed transfers and reconstructed encounters are separate. See the [Atlas guide](../docs/atlas_v1.3/) for access and attribution.

| Sheets | What to use |
|---|---|
| 00–03 | Overview, archives, records and family representatives. The 172 marginal fits include three families outside the structural sample. |
| 04–05 | 387 observations and the 676-row eligibility crosswalk. Use network_id to distinguish school years. Both years share one record_id and one family. The analysis key is record_id except for the two school streams, where it is network_id. |
| 06–10 | Permissions, dictionary, source reviews, importer checks and revised credit decisions. Read the revised decisions with the source-specific terms. The 22 importer checks found ten repairs. IVS 2025, baboon and Malawi event bundles remain withheld. |
| 11–15 | The 41 recovered settings, new and corrected evaluations, observation definitions, predictive accuracy and inventory counts. |
| 16–20 | Seven [source decisions](trajectory_sources.csv), five reconstruction rules, 144 alternative-view comparisons, 57 behavioural checks and five airport settings. The PRC sample has its own identifier and shares OpenSky provenance. |
| 21–23 | [Coverage by analysis](analysis_coverage.csv), [propensity qualification](propensity_audit.csv) for all 387 networks and [family-weighted results](propensity_results.csv). |
| 24–25 | [Recovery of 23 partial trajectories](horizon_recovery.csv) and [all 184 network and horizon combinations](horizon_settings.csv), including settings without support. |

The primary spreading comparison has 354 observations in 154 families. Each eligible family contributes total weight one. The 354 trajectories with at least four horizons and the fixed 73-network sample answer different questions. Five genuinely new families are identified separately from computational recovery, corrected records and alternative views. The airport day was already explored under the directed design and remains a separate sensitivity check. These tables contain summaries only.

The [coverage audit](../data/atlas_coverage/) distinguishes the primary propensity analysis (177 networks) from the rolling sensitivity analysis (220 networks). Sheet 22 shows rolling estimates where the repeated-support rule holds. Sheets 24 and 25 describe the horizon measurements behind the trajectory classifications.

## Reproduction

From this directory, validate the supplied workbook with `python validate.py`. It checks all 25 tables against their CSVs, 8,207 hyperlink targets, family weights, eligibility and source joins.

Build the workbook from the supplied CSV files using Node with `@oai/artifact-tool`, or set `ARTIFACT_MODULE` to its module URL. Validation requires pandas, NumPy and PyArrow.

```sh

node workbook.mjs
python validate.py
```

The [analysis workflow](../experiments/atlas_corrections/) describes how to produce the annotated inputs. Use a separate working directory for upstream processing. The [licensing guide](LICENSING_AND_PERMISSIONS.md) and [third-party notices](THIRD_PARTY_NOTICES.md) explain the source-specific conditions.
