# A curvature principle governs spreading in temporal networks

**Aurélien Pélissier** · Research code, data and reproducibility materials

[**Read the paper and Supplementary Information**](manuscript/Temporal_Network_Curvature_manuscript.pdf) · [**Supplementary Data 1**](supplementary_data_1/Supplementary_Data_1_Temporal_Network_Atlas.xlsx) · [**Figures**](figures/) · [**Zenodo**](https://doi.org/10.5281/zenodo.25033849)

[**Pollination study · Which flowers benefit from the next visit?**](experiments/pollination/) · [Held-out results and matching checks](data/pollination/) · [Figure](figures/pollination/pollination_evidence.pdf)

[**Companion investigation · Interaction organization as a controllable resource**](experiments/response_control/resources/) · [Service results and figures](data/response_control/resources/) · [Original decision study](experiments/response_control/)

If you have six opportunities to make contact, should you reach six people once or two people three times each? At a transmission probability of 0.5, concentrating the contacts reduces the expected number of people reached from **3 to 1.75** when a single success is enough. If each recipient needs two successes, the same change increases the expected number from **0 to 1**.

The paper connects this reversal to the curvature of the local response. It then asks how repeated encounters and time-respecting paths shape spreading through an entire network.

[![Figure 1. The Temporal Network Atlas, activity patterns, structural map and six-contact example.](figures/fig1_temporal_atlas.png)](figures/fig1_temporal_atlas.pdf)

> **[Atlas v1.3 on Zenodo](https://doi.org/10.5281/zenodo.25033849)** · The revised [Figure 1](figures/fig1_temporal_atlas.pdf), [S2](figures/figB2_atlas_structural_geometry.pdf) and [S3](figures/figB3_atlas_timing_and_dynamics.pdf) use the [fixed-reference map](data/atlas_consolidated/figure_inputs/fixed_reference/). The compiled paper and other artwork are earlier snapshots. Use the [corrected tables](docs/atlas_v1.3/) for current estimates.

*Figure 1 · The Atlas contains 5.82 billion nonredundant elapsed-time events (5,818,356,287). The structural map covers 387 networks from 174 source families across ten scientific domains.*

## Explore the evidence

| Question | Evidence | Start here |
| --- | --- | --- |
| How diverse are the networks? | Waiting times, interaction propensity, observation scale and the structural map | [Atlas workbook and 25 CSV tables](supplementary_data_1/) · [Coverage audit](data/atlas_coverage/) |
| When does concentrating contacts help? | Partner multiplicities, local response curvature and ordering | [Python library](src/temporal_curvature/) · [Lean proofs](lean/) |
| How well can we predict spreading? | Reach bounds, held-out comparisons and changes with the observation horizon | [Consolidated estimates](data/atlas_consolidated/) · [Figure inputs](data/atlas_consolidated/figure_inputs/) |
| How much does the measurement rule matter? | Biological measurements, observational robustness and reconstructed encounters | [Figure index](figures/) · [Trajectory studies](experiments/trajectory_robustness/) |
| Do these effects appear in experiments? | Robots, wireless sensors, local communication and wide-area GossipSub | [Field experiments](docs/field-experiments.md) · [Wide-area results](experiments/distributed_gossipsub/wan_2026/) |

### Reading the Atlas

Each analysis uses the observations that support its measurement. Networks from the same study or platform can share a source family. The [eligibility table](supplementary_data_1/analysis_eligibility.csv) gives the decision for each observation.

| Analysis | Networks | Families |
| --- | ---: | ---: |
| Structural characterization | 387 | 174 |
| Observation robustness | 353 | 163 |
| Primary interaction propensity | 177 | 103 |
| Rolling propensity sensitivity | 220 | 106 |
| Primary spreading and trajectories with at least four horizons | 354 | 154 |
| Fixed sample at all eight horizons | 73 | 68 |
| Common sample across analyses | 171 | 97 |

The family-weighted share favouring multiplicative propensity is **66.3%** in the primary analysis and **73.9%** under rolling validation. The [selection analysis](data/atlas_coverage/) explains why these estimates apply to qualified observations.

All 354 primary networks now have at least four measured horizons. Within the same 73 networks observed across the full range, native spreading is suppressed relative to a timestamp permutation in **23 of 73** at one mean gap and **58 of 73** at 200 mean gaps. See [Figure 3](figures/fig3_spreading_crossovers.pdf), [Figure S6](figures/figS5_spreading_robustness.pdf) and the [trajectory classifications](data/atlas_consolidated/trajectory_regimes.csv).

## Reproduce the example

Use Python 3.10 or later in a virtual environment. The six-contact calculation requires no event downloads.

```bash
git clone https://github.com/AI-MathPhys/temporal-network-curvature.git
cd temporal-network-curvature
python -m pip install -e .
tnc-info --check
```

```python
import numpy as np
from temporal_curvature import local_efficiency_per_contact, threshold_response

dispersed = np.ones(6, dtype=np.int64)
concentrated = np.array([3, 3], dtype=np.int64)
for hits in (1, 2):
    response = threshold_response(r=hits, p=0.5, c_max=8)
    print([round(6 * local_efficiency_per_contact(x, response), 2)
           for x in (dispersed, concentrated)])
# [3.0, 1.75]
# [0.0, 1.0]
```

## Reproduce the paper

1. Find the figure, its page in the [paper](manuscript/Temporal_Network_Curvature_manuscript.pdf) and the associated data in the [figure index](figures/).
2. Start with the [reproducibility guide](docs/REPRODUCIBILITY.md) to verify the published tables without downloading restricted events. The [expansion](experiments/atlas_expansion/) and [recovery](experiments/atlas_coverage/) instructions describe how to rerun those analyses from eligible source data.
3. Follow the [formal verification guide](lean/) for the core mechanized results. The opening of the Supplementary Information gives the proof scope and identifies the corollaries proved directly in the paper.

The original `atlas381` experiments are preserved for comparison. Use the [consolidated tables](data/atlas_consolidated/) for the current manuscript. Separate trajectory reconstructions and slot-indexed transfers do not enter the elapsed-time event total.

## Data access and citation

The [permanent Atlas DOI](https://doi.org/10.5281/zenodo.25033849) resolves to the latest **published** version. The [v1.3 inventory](data/atlas_expansion/inventory.csv) covers 370 records from 181 families. Direct files and verified equivalents account for 2,577,453,259 of 5,818,356,287 elapsed-time events. The remaining 3,240,903,028 require provider access. See the [record-level coverage](docs/atlas_v1.3/EVENT_COVERAGE.csv) and [release guide](docs/atlas_v1.3/).

For the corrected inputs, read [the correction notes](docs/atlas_v1.3/CORRECTIONS.md), [source credits](docs/atlas_v1.1/SOURCE_CREDITS.csv), [additional credits](docs/atlas_v1.3/V1_2_CREDITS.csv) and [file-specific terms](docs/atlas_v1.3/DATA_LICENSES.md). The [access guide](docs/atlas_v1.3/DATA_ACCESS_AND_RECONSTRUCTION.md) explains how to obtain restricted sources. The [MIT licence](LICENSE) covers the code.

Please cite the paper, the dataset version you used and the original data providers. [Citation metadata](CITATION.cff) is available for reference managers.

> Pélissier, A. (2026). *A curvature principle governs spreading in temporal networks*. [Manuscript and Supplementary Information](manuscript/Temporal_Network_Curvature_manuscript.pdf).
>
> Pélissier, A. (2026). *Temporal Network Atlas*. Zenodo. [https://doi.org/10.5281/zenodo.25033849](https://doi.org/10.5281/zenodo.25033849).
