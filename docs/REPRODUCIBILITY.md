# Reproducing the paper

Start with the [figure index](../figures/). Each row gives a page of the [paper and Supplementary Information](../manuscript/Temporal_Network_Curvature_manuscript.pdf), the figure PDF and links to its evidence.

## Check the public results

Use a virtual environment with Python 3.12. Run these commands from the repository root. The checks use local files and require no provider accounts.

```sh
python -m pip install -e . pyarrow
tnc-info --check
python experiments/atlas_corrections/validate.py
python experiments/atlas_coverage/validate_public.py
cd supplementary_data_1
python validate.py
cd ..
```

The first command after installation checks the library. The two Atlas validators check event totals, analysis samples, family weighting, predictions and observation horizons. The workbook validator compares all 25 sheets with their CSV tables and checks source links.

## Trace a result

| Question | Files and methods |
| --- | --- |
| Which records and networks enter the paper? | [Inventory](../data/atlas_expansion/inventory.csv), [eligibility](../supplementary_data_1/analysis_eligibility.csv) and [coverage analysis](../data/atlas_coverage/) |
| How were the maps and estimates made? | [Consolidated tables](../data/atlas_consolidated/), [figure inputs](../data/atlas_consolidated/figure_inputs/) and [UMAP coordinates](../data/atlas_consolidated/figure_inputs/fixed_reference/) |
| Which results have formal proofs? | [Lean build and axiom checks](../lean/) |
| Where are the biological and observation-scale tests? | [Figure 4 and supplementary figure index](../figures/), [trajectory analysis](../experiments/trajectory_robustness/) |
| Where are the hardware and network measurements? | [Experiments and results](field-experiments.md) |

## Intervention and proof checks

[Figure 6 and Part H](../experiments/response_control/) include instructions for reproducing the cost and transfer tables with public inputs. The [Figure 6 tests](../tests/test_intervention_figures.py) check the plotted summaries, including the different denominators for qualifying decisions. The [Lean guide](../lean/) gives the statement-by-statement scope and verification commands.

## Rebuild from event data

Use the [Atlas guide](atlas_v1.3/) to locate the deposited arrays or obtain the required inputs from their providers. Keep restricted records outside Git. Follow the [source and clock workflow](../experiments/atlas_corrections/) for the order of operations, including the [population and prediction analyses](../experiments/atlas_expansion/) and [coverage protocol](../experiments/atlas_coverage/).

Run the local checks above after rebuilding. The [figure manifest](../figures/manifest.csv) gives the SHA-256 digest of each figure PDF. The figure inputs contain numerical values for analysis and plotting.
