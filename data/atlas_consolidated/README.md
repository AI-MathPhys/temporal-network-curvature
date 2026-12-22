# Consolidated Atlas estimates

[Processing and refit protocol](../../experiments/atlas_expansion/) · [Expansion inputs](../atlas_expansion/) · [Trajectory provenance](../../experiments/trajectory_robustness/atlas_registry.csv) · [Airport analysis](../../experiments/trajectory_robustness/AIRPORT_ATLAS.md)

The [figure inputs](figure_inputs/) and [Supplementary Data 1](../../supplementary_data_1/) describe **387 networks in 174 families**. The spreading analysis uses **354 networks in 154 families**. It includes the MAWI packet view. The flow view is a sensitivity analysis. Slot-indexed transactions and separately reconstructed trajectories are outside these counts.

The [prediction refit](../atlas_expansion/refit_residual_cv_benchmark.csv) compares models on family-grouped splits and held-out domains. The [five-family transfer test](../atlas_expansion/accuracy.csv) scores observations before refitting. The airport-day analysis is separate.

Use the [reproduction guide](../../docs/REPRODUCIBILITY.md) to check the tables. To rerun the processing steps, follow the [source and clock workflow](../../experiments/atlas_corrections/).

| Files | Estimand |
|---|---|
| certificates, family_certificates | Per-condition counts and expected-reach bounds averaged before forming family contrasts. At the primary condition, 69 network and 36 family directions agree with simulation. Keep the three secondary first-pass sign discrepancies distinct from the [three numerical flags](../atlas_expansion/historical_exceptions.csv). |
| ordering, responses | Empirical order, simultaneous support, 4,000-resample family intervals and positive native-minus-shuffled differences on the common five-probability grid. |
| family_clocks, clock_groups, propensity | One clock representative per family and group medians, with the source classification retained. Propensity shares assign each eligible family total weight one. |
| matched_operators, stability_medians | Network-level sign agreement, concordance conditional on both certificates, and median rank correlations across family means. Constant simultaneity after union is omitted. |
| trajectory_grid, crossing_detection | At least four horizons in 354 networks from 154 families, with 73 complete trajectories from 68 families. Forward detection includes multiple crossings. Timing is conditional on a forward match, with 114 matches common to all methods. |
| trajectory_classifications, trajectory_regimes | One classification per eligible network and both raw and family-weighted proportions before and after [recovery](../atlas_coverage/), including the recovered subset separately. |
| adjusted_descriptors, adjusted_stability | Cubic spline adjustment for network size with four knots followed by family-weighted rank correlation. For rounding and duplicate clipping at two mean gaps the median correlations are 0.431 for timing (F1–F8) and 0.938 for structure (I1–I9). |
| local_baselines | One-hop and tree baselines on the expanded panel with 1,000 family resamples. |
| regimes | Exploratory groups based on upper gap and saturation. Both network and family-weighted correlations are supplied. |

The trajectory [archive builder](../../experiments/trajectory_robustness/package.py) takes an output path named atlas_v1_trajectories.zip outside its source directory. It verifies paired tables, excludes source trajectories and includes SHA-256 checksums. Flight-level redistribution is excluded. Credit The OpenSky Network and follow the applicable publication terms.
