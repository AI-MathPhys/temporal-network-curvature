# Pollination analysis tables

[Methods, data sources and reproduction](../../experiments/pollination/) · [Vector figure](../../figures/pollination/pollination_evidence.pdf)

All tables are aggregate results. Empty numeric fields represent unavailable estimates. A future row uses eligible plants first seen in 2018. An all2018 row allows plants also seen in training. Quantities for alternative assignments sum empirical cell means and remain observational.

| File | Interpretation |
|---|---|
| audit.json | Source coverage, reconciliation, training split, order support and resource sensitivity |
| dose.csv | Flowers and fruit set by cultivar and visit count. Rows in different samples overlap. |
| metrics.csv, sensitivity.csv | Held-out Brier error or RMSE and absolute error. Lower scores are better. Plant, block, cultivar and farm splits retain whole groups. The supplemental plant model includes regularized plant intercepts. |
| contrasts.csv | Three pairs of cultivars, oriented by the 2017 gain and compared to reversed doses, equal doses or two additional visits. Primary equals one for the prespecified extreme pair. |
| permutations.csv, coarsening.csv | Six assignments of doses 1, 2, 3 and the cost of randomly orienting doses within an indistinguishable pair. The best and anonymous best are computed separately within each sample. |
| budget.csv | All 27 assignments at doses 1 to 3, including the training leader at each budget |
| within_plant.csv, matched_cells.csv | Equal-stratum and fixed-effect contrasts, matched sample sizes and signs. The fixed estimate uses weights n_low times n_high divided by their sum. Missing intervals mark fewer than five contributing plants. |
| mixed.csv, same_composition.csv, order_support.csv | Order and timing checks. The overlap row filters held-out residuals to unordered counts with both first identities. The dated_weight fit in metrics.csv refits after omitting the calendar conflict. |
| intervals.csv, uncertainty.csv | Plant-cluster percentile intervals with the number of valid draws. Prediction intervals resample fixed paired errors. Test-year contrasts condition on the training choice. An attempted count of zero indicates a point-only sensitivity. |
| apple.csv, apple_plans.csv, apple_support.csv | Separate denominators by outcome and year. Spread means 3+3 and concentrate means 1+5. The support file requires all three doses in the same farm and year. |
| webs.csv, sites.csv, site_comparison.csv, focal.csv | Monthly and site summaries, plus focal species coverage. Frequency uses the workbook's abundance-weighted matrix. Rate divides by floral abundance. Tail fractions compare the absolute site contrast with all 70 four-versus-four splits as a descriptive reference. They do not establish random treatment assignment. |
| timing.json | Independent checks on strict timestamp processing using the actual Stage 2 kernels and a legacy comparator |

The mixed-weight model uses grams. Apple pollen and tubes average the available stigma values per flower. Fruit set is binary. Seed count is recorded separately. No source observations are redistributed.
