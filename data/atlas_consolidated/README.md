# Consolidated Atlas estimates

[Processing and refit protocol](../../experiments/atlas_expansion/) · [Expansion inputs](../atlas_expansion/) · [Trajectory provenance](../../experiments/trajectory_robustness/atlas_registry.csv) · [Airport analysis](../../experiments/trajectory_robustness/AIRPORT_ATLAS.md)

The [clock revision](../../docs/atlas_v1.3/) changes five inputs. Use these tables, the revised workbook and the CSVs in figure_inputs for current numerical results. Archived graphics are unchanged.

The original 341 primary observations plus seven recovered computations give 348. Replacing the MOOC and school records with corrected MOOC and two independently timed school years adds one observation. Five new elapsed-time families give **354 observations in 154 families**. Only the packet view of MAWI is in the primary cohort. The 387-observation geometry includes another 33 streams with insufficient support or incompatible representations. Slot-indexed transactions and separate trajectory analyses do not enter those counts.

Run from the repository root with Python, NumPy, pandas, PyArrow, SciPy and scikit-learn installed.

```sh
python experiments/atlas_expansion/paper_tables.py data data/atlas_consolidated
```

Each CSV has a matching Parquet table. Historical atlas381 inputs remain available for reproduction. The [refitted predictions](../atlas_expansion/refit_residual_cv_benchmark.csv) and [five-family transfer results](../atlas_expansion/accuracy.csv) use separate evaluation designs. The refit compares fitted models on family-grouped splits and held-out domains. The five additions were scored before refitting. The selected airport day is outside both tests.

| Files | Estimand |
|---|---|
| certificates, family_certificates | Per-condition counts and expected-reach bounds averaged before forming family contrasts. At the primary condition, 70 network and 37 family directions agree with simulation. Keep the three secondary first-pass sign discrepancies distinct from the [three numerical flags](../atlas_expansion/historical_exceptions.csv). |
| ordering, responses | Empirical order, simultaneous support, 4,000-resample family intervals and positive native-minus-shuffled differences on the common five-probability grid. |
| family_clocks, clock_groups, propensity | One clock representative per family and group medians, with the source classification retained. Propensity shares assign each eligible family total weight one. |
| matched_operators, stability_medians | Network-level sign agreement, concordance conditional on both certificates, and median rank correlations across family means. Constant simultaneity after union is omitted. |
| trajectory_grid, crossing_detection | At least four horizons in 354 networks from 154 families, with 73 complete trajectories from 68 families. Forward detection includes multiple crossings. Timing is conditional on a forward match, with 113 matches common to all methods. |
| trajectory_classifications, trajectory_regimes | One classification per eligible network and both raw and family-weighted proportions before and after [recovery](../atlas_coverage/), including the recovered subset separately. |
| adjusted_descriptors, adjusted_stability | Cubic spline adjustment for network size with four knots followed by family-weighted rank correlation. The historical summary accidentally classified the auxiliary I5_macro_split_stability diagnostic as timing. Restricting the calculation to F1–F8 gives 0.441 on the historical sample and 0.436 on the expanded sample for duplicate clipping at two mean gaps. The corresponding structural medians are 0.943 and 0.938. |
| local_baselines | One-hop and tree baselines on the expanded panel with 1,000 family resamples. |
| regimes | Exploratory groups based on upper gap and saturation. Both network and family-weighted correlations are supplied. |

The trajectory [archive builder](../../experiments/trajectory_robustness/package.py) takes an output path named atlas_v1_trajectories.zip outside its source directory. It verifies paired tables, excludes source trajectories and includes SHA-256 checksums. Flight-level redistribution is excluded. Credit The OpenSky Network and follow the applicable publication terms.
