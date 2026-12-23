# A curvature principle governs spreading in temporal networks

[![Paper PDF](https://img.shields.io/badge/Paper-PDF-b31b1b.svg)](manuscript/Temporal_Network_Curvature_manuscript.pdf)
[![Temporal Network Atlas DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25033849.svg)](https://doi.org/10.5281/zenodo.25033849)
[![Supplementary Data 1](https://img.shields.io/badge/Supplementary_Data_1-XLSX-217346.svg)](supplementary_data_1/Supplementary_Data_1_Temporal_Network_Atlas.xlsx)
[![Figures](https://img.shields.io/badge/Figures-6_main_%2B_21_supplementary-087f8c.svg)](figures/)
[![Lean 4](https://img.shields.io/badge/Lean_4-4.30.0_%7C_0_sorry-6f42c1.svg)](lean/)
[![Python 3.10+](https://img.shields.io/badge/Python-3.10%2B-3572a5.svg)](pyproject.toml)
[![MIT licensed software](https://img.shields.io/badge/Code-MIT-30914c.svg)](LICENSE)

**Aurélien Pélissier** · [Read the paper](manuscript/Temporal_Network_Curvature_manuscript.pdf) · [Explore the Atlas](docs/atlas_v1.3/) · [Reproduce the results](docs/REPRODUCIBILITY.md) · [Check the proofs](lean/)

## Abstract

The search for universal principles governing collective behaviour has long motivated the study of complex networks. Advances in time-resolved measurements have revealed striking regularities in the temporal organization of interactions. Yet the same organization can accelerate one process and inhibit another, leaving the general relationship between network structure and collective dynamics unresolved. Here we assemble the Temporal Network Atlas, encompassing 5.8 billion events in systems ranging from cosmic-ray detector arrays to ant colonies and human societies. Despite the diversity of these systems, we establish a universal curvature principle relating the distribution of interactions to how their effects change with repeated exposure. Extending this principle to collective spreading yields parameter-free predictions that we validate across empirical networks and controlled physical experiments. We further show how this principle guides real-world decisions, from communication scheduling to contact prioritization, even when individual responses are incompletely known. Our findings locate universality in the relationship between interactions and their consequences, motivating a shift from timing-centred to response-centred network science.

## The paper in six figures

| | |
| :---: | :---: |
| [![Figure 1. The Temporal Network Atlas](figures/fig1_temporal_atlas.png)](figures/fig1_temporal_atlas.pdf)<br>**1 · The Temporal Network Atlas** | [![Figure 2. The curvature principle](figures/fig2_curvature_principle.png)](figures/fig2_curvature_principle.pdf)<br>**2 · The curvature principle** |
| [![Figure 3. Spreading along causal paths](figures/fig3_spreading_crossovers.png)](figures/fig3_spreading_crossovers.pdf)<br>**3 · Spreading along causal paths** | [![Figure 4. Biological responses](figures/fig4_biology_observation.png)](figures/fig4_biology_observation.pdf)<br>**4 · Biological responses** |
| [![Figure 5. Reversals in physical experiments](figures/fig5_prediction_control.png)](figures/fig5_prediction_control.pdf)<br>**5 · Reversals in physical experiments** | [![Figure 6. Interventions under uncertainty](figures/fig6_operational_applications.png)](figures/fig6_operational_applications.pdf)<br>**6 · Interventions under uncertainty** |

Select a figure to open its vector PDF. The [figure index](figures/) and [supplementary figure list](figures/#supplementary-figures) link all 27 figures to manuscript pages and supporting analyses.

## Explore the evidence

| Question | Evidence | Start here |
| --- | --- | --- |
| How diverse are the networks? | Waiting times, interaction propensity, observation scale and the structural map | [Atlas workbook and 25 CSV tables](supplementary_data_1/) · [Coverage audit](data/atlas_coverage/) |
| When does concentrating contacts help? | Partner multiplicities, local response curvature and ordering | [Python library](src/temporal_curvature/) · [Lean proofs](lean/) |
| How well can we predict spreading? | Reach bounds, held-out comparisons and changes with the observation horizon | [Consolidated estimates](data/atlas_consolidated/) · [Figure inputs](data/atlas_consolidated/figure_inputs/) |
| How much does the measurement rule matter? | Biological measurements, observational robustness and reconstructed encounters | [Figure index](figures/) · [Trajectory studies](experiments/trajectory_robustness/) |
| Do these effects appear in experiments? | Robots, wireless sensors, local communication and wide-area GossipSub | [Field experiments](docs/field-experiments.md) · [1,284 wide-area trials](experiments/distributed_gossipsub/wan_2026/resource_sub/results_1284/) |
| How can we choose an intervention with incomplete information? | Schedule selection, contact prioritization, practice and advertising | [Figure 6 and Part H](data/response_control/) · [Decision analysis](experiments/response_control/) |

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

All 354 primary networks have at least four measured horizons. Within the same 73 networks observed across the full range, native spreading is suppressed relative to a timestamp permutation in **23 of 73** at one mean gap and **58 of 73** at 200 mean gaps. See [Figure 3](figures/fig3_spreading_crossovers.pdf), [Figure S6](figures/figS5_spreading_robustness.pdf) and the [trajectory classifications](data/atlas_consolidated/trajectory_regimes.csv).

## Try the six-contact example

If you have six opportunities to make contact, should you reach six people once or two people three times each? With a success probability of 0.5, concentrating contacts reduces the expected number reached from **3 to 1.75** when one success suffices. If each recipient needs two successes, concentrating contacts increases the expectation from **0 to 1**.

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
2. Start with the [reproducibility guide](docs/REPRODUCIBILITY.md) to verify the published tables without downloading restricted events. The [analysis workflow](experiments/atlas_corrections/) describes how to rebuild the estimates from authorized inputs.
3. Use the [Lean guide](lean/) to check all 14 numbered statements. It links each proof to the paper and shows how the [response](lean/Curvature/Response/) and [reachability](lean/Curvature/Reach/) results share their mathematical foundations.

## Data access and citation

The [Atlas on Zenodo](https://doi.org/10.5281/zenodo.25033849) contains event files, reconstruction tools and supporting analyses. The [elapsed-time inventory](data/atlas_expansion/inventory.csv) counts 370 records from 181 families. Some records supply several network observations. Slot-indexed transfers and reconstructed trajectories are counted separately.

The deposit covers **2,577,453,259 events** directly or through verified equivalents. The remaining **3,240,903,028** require provider access. Use the [Atlas guide](docs/atlas_v1.3/) to find a record, check its terms and obtain the corresponding data. The [MIT licence](LICENSE) covers the code.

Please cite the [paper](manuscript/Temporal_Network_Curvature_manuscript.pdf) ([Zenodo preprint DOI](https://doi.org/10.5281/zenodo.25469638)), the [Atlas](https://doi.org/10.5281/zenodo.25033849) and the original data providers for the records you use. [Citation metadata](CITATION.cff) is available for reference managers.
