# Which Atlas files should I download?

Use the [Atlas deposit](https://doi.org/10.5281/zenodo.25033849) and its `SHA256SUMS.txt` file. The names below match the files on Zenodo. The paper and its figures are also available [directly on GitHub](../../manuscript/).

| Goal | File or lookup |
| --- | --- |
| Check a result without downloading events | [Supplementary Data 1](../../supplementary_data_1/) and [analysis tables](../../data/atlas_consolidated/) |
| Inspect the experimental and analysis package | `atlas_v1_analysis_and_experiments.zip` |
| Reproduce the structural map | `atlas_v1_umap.zip` and [display coordinates](../../data/atlas_consolidated/figure_inputs/fixed_reference/) |
| Find one event stream | Look up `archive` and `member` by `record_id` in [event coverage](EVENT_COVERAGE.csv). A vertical bar separates multiple files. |
| Reconstruct an equivalent view or process authorized inputs | `atlas_v12_reconstruction.zip`, also available [here](reconstruction.zip) with [instructions](DATA_ACCESS_AND_RECONSTRUCTION.md) |
| Check a source licence | [Terms](DATA_LICENSES.md) and the [credit tables](README.md#credits-and-verification) |

## Event projections

The [projection credits](PROJECTION_CREDITS.csv) list the individual archive members, checksums and attribution. Rows here count physical entries. Use the [elapsed-time inventory](../../data/atlas_expansion/inventory.csv) to count events across studies.

| Archive | Projections | Rows |
| --- | ---: | ---: |
| `atlas_v12_additional_attribution.zip` | 2 | 19,848,176 |
| `atlas_v12_attributed_events.zip` | 10 | 60,158,096 |
| `atlas_v12_biotic_events.zip` | 2 | 14,859,761 |
| `atlas_v12_noncommercial_events.zip` | 2 | 578,668 |
| `atlas_v12_public_source_events.zip` | 3 | 6,331,712 |
| `atlas_v12_sharealike_events.zip` | 27 | 124,002,764 |

## Robot data

The [Dryad Byzantine robot-swarm data](https://doi.org/10.5061/dryad.zcrjdfnj3) contain **147,018 events on 840 nodes** after parsing trial clocks and removing duplicate runs. In `atlas_v1_shards_cc0_public_domain.zip`, open `shards/Computing_and_cybersecurity/dryad-byzantine-robot-swarm.npz`.

For the paper's physical cue experiment, use the [40 Robotarium trials](../../experiments/physical_robotarium/physical_runs/).
