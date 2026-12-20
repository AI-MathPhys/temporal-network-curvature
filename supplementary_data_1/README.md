# Supplementary Data 1 — Temporal Network Atlas

[Excel workbook](Supplementary_Data_1_Temporal_Network_Atlas.xlsx) · [Field definitions](data_dictionary.csv) · [Analysis tables](../data/atlas_consolidated/)

The 1,537 resource records describe 286 source families at 136 archives. Four external benchmark records bring the crosswalk to 1,541 records, 289 families and 140 sources. The corrected elapsed-time inventory contains 5,818,370,433 nonredundant events. The Dryad robot swarm contributes 147,018 verified events on 840 nodes. Correcting this entry removes 92,613 events from the earlier count. The network analyses already used the corrected stream. The slot-indexed Solana count is separate. Do not sum alternative representations or add encounter counts to this total.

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

The [coverage audit](../data/atlas_coverage/) preserves the original 177-network propensity panel. The repeated-support rolling sensitivity covers 220 networks. Sheet 22 shows its estimates only where the repeated-support rule holds. The additional horizon measurements update sheets 04 and 05. Classifications at the primary spreading condition remain unchanged. The horizon experiment uses its own sampling budget.

## Reproduction

From this directory, validate the supplied workbook with `python validate.py`. It checks all 25 tables against their CSVs, 8,207 hyperlink targets, family weights, eligibility and source joins.

To rebuild, install pandas, NumPy and PyArrow, and provide a Node installation that resolves @oai/artifact-tool or set ARTIFACT_MODULE to its module URL. Run these commands from a clean checkout. They regenerate the publication tables and workbook in this directory.

```sh
python consolidate.py
node workbook.mjs
python validate.py
```

The [fixed input snapshot](inputs/review_tables.zip) provides the pre-consolidation versions of the tables that change. The script verifies its SHA-256 and reads the remaining inputs from this checkout, including [the recovery and coverage audit](../data/atlas_coverage/), [the expansion](../data/atlas_expansion/) and [the trajectory study](../experiments/trajectory_robustness/). No manuscript repository or private Git history is required.

The older build.py, extend.py, validation reports and twelve-source review document earlier snapshots. For the current release use sheets 06, 08–10 and 16, and the source notices in the corrected release package. Data reuse is subject to each source's terms. None of the alternative figure renderers in the legacy directory is required for this workbook.
