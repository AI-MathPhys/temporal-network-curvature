# Source data for manual figure updates

Run `python scripts/atlas_figure_inputs.py` from the repository root with pandas, NumPy and SciPy. The script prepares these CSVs without rendering or replacing figures.

| Table | Use |
|---|---|
| [network_panels](network_panels.csv) | Fixed coordinates and descriptors for 387 observations. Filter spreading to obtain the 354 predictions, signed errors and reconstructed bounds. The two school years share provenance but have separate network keys. |
| [region_counts](region_counts.csv) | Domain-by-region counts for the descriptive nine-region Leiden map. |
| [fit_counts](fit_counts.csv) | Marginal waiting-time fits for 172 family representatives. |
| [transfer_errors](transfer_errors.csv) | Five newly evaluated families, one row per family, with absolute errors before refitting. |
| [ladder](ladder.csv) | Counts for available observations within the 331 trajectories and separately the 68 complete trajectories. |
| [rank_tails](rank_tails.csv) | Median and quartiles of within-network native minus shuffled rank tails, at the three ranks retained for the full sample. |
| [stability](stability.csv) | Median family-weighted rank correlations across F1–F8 and I1–I9. Raw and spline-adjusted columns use the same matched records. |

Use these tables with the [consolidated estimates](../) and [Supplementary Data 1](../../../supplementary_data_1/). Blank cells indicate unavailable estimates. Keep the separately selected trajectory and airport samples outside these denominators.
