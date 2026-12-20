# Manual figure updates for Atlas v1.3

The figure files are unchanged. This guide follows the **visible panels** of the current manuscript PDFs. Some PDFs also contain obscured text from older layouts. When replacing a panel, remove the superseded vector objects so search and accessibility tools read the same labels that readers see.

Use the [plot inputs](../../data/atlas_consolidated/figure_inputs/), [consolidated estimates](../../data/atlas_consolidated/), [model refit](../../data/atlas_expansion/refit_residual_cv_benchmark.csv) and [workbook tables](../../supplementary_data_1/). Join observations by network_id, including the two timed school years. The 2,093 ordering comparisons and 2,025 simulated network–horizon pairs have different eligibility rules.

## Figure 1 · fig1_temporal_atlas.pdf

- **a** Keep 5.82B, 387, ten domains and the domain counts. Only a full-precision annotation would need 5,818,356,287.
- **b** Keep the schematic traces and printed two-decimal medians. Redraw the animal and automated confidence bars from [clock_groups.csv](../../data/atlas_consolidated/clock_groups.csv). Animals use 22 families, median 0.559 and interval 0.489–0.699. Cyber, IoT and robotic systems use 30 families, median 0.590 and interval 0.470–0.695. Mangal and GloBI remain in the overall estimate as two ecological compilations outside the displayed classes.
- **c** Keep all four marginal-fit bars. Redraw the propensity bar in the present order. Additive **16.0%**, inconclusive **17.7%**, multiplicative **66.3%**. Use the unrounded expanded primary proportions from [propensity.csv](../../data/atlas_consolidated/propensity.csv) for widths. Shorten the timing bar from 0.436 to **0.431**. Keep structural at 0.938.
- **d** Replace all 387 positions with umap_x and umap_y from [network_panels.csv](../../data/atlas_consolidated/figure_inputs/network_panels.csv). Use region_k9 as colour. Only Mangal changes class, from R3 to R2, but the refit changes the whole layout. Anchor each leader to the same labelled observation by ID. Use the identical orientation and limits throughout the maps in the supplement. Region counts R1 to R9 are 15, 39, 58, 23, 88, 22, 61, 47 and 34.
- **e** No changes.

## Figure 2 · fig2_curvature_principle.pdf

**c** Replace 2,094 with **2,093**. Use [ordering.csv](../../data/atlas_consolidated/ordering.csv). The stacked bar uses fam_order, fam_cross and their remainder. The support line uses fam_support. Below, Net and Fam give percentages. Preserve full precision when plotting.

| D/μ | Networks | Families | Ordered Net | Ordered Fam | Crossing Fam | Support Net | Support Fam |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 352 | 152 | 60.5 | 64.3 | 33.6 | 9.9 | 19.1 |
| 2 | 353 | 153 | 61.8 | 62.2 | 34.4 | 8.8 | 18.5 |
| 5 | 353 | 153 | 55.0 | 60.8 | 36.4 | 10.5 | 22.2 |
| 10 | 354 | 154 | 48.6 | 55.8 | 42.2 | 11.9 | 26.6 |
| 20 | 325 | 137 | 39.7 | 55.5 | 42.4 | 15.4 | 32.1 |
| 50 | 171 | 105 | 52.6 | 54.4 | 43.7 | 23.4 | 34.8 |
| 100 | 105 | 91 | 55.2 | 54.0 | 43.8 | 40.0 | 43.6 |
| 200 | 80 | 72 | 61.3 | 58.2 | 39.1 | 43.8 | 45.5 |

**d** Keep the theory curve. Refresh the two lower sets of lines from [responses.csv](../../data/atlas_consolidated/responses.csv) using 100 × positive by cohort, hits and p. Panels a and b are unchanged. The 47-stream low-recurrence subset in e excludes Mangal both before and after the correction.

## Figure 3 · fig3_spreading_crossovers.pdf

**c** Replace both point estimates and 95% family-bootstrap intervals. Use the family-grouped model rows, columns famw_r, famw_r_ci_lo and famw_r_ci_hi. The final row is the parameter-free M7 DMP model. The last two columns below also supply the network correlation and family-weighted MAE in the spreading supplement.

| Method | Family r | Low | High | Network r | MAE |
| --- | --- | --- | --- | --- | --- |
| Timing | 0.322 | 0.202 | 0.443 | 0.204 | 0.601 |
| Structure | 0.390 | 0.256 | 0.527 | 0.315 | 0.540 |
| Regions | 0.350 | 0.191 | 0.494 | 0.338 | 0.566 |
| Exact two-hop | 0.808 | 0.733 | 0.873 | 0.689 | 0.317 |
| Frozen Cap-4 | 0.855 | 0.777 | 0.913 | 0.781 | 0.261 |
| Midpoint | 0.975 | 0.964 | 0.985 | 0.967 | 0.131 |
| Temporal DMP | 0.978 | 0.966 | 0.987 | 0.965 | 0.123 |

**d** Plot the absolute value of twohop_residual for the 354 eligible observations from network_panels.csv. The left x variable is mech_ho_frontier_max with the line at **3.206** instead of 3.314. The right x variable is 100 × mech_finite_sat_2hop with the line at **1.76%**. Colour by learned_validity_regime. Check counts of 138 low frontier, 108 saturation and 108 deeper branching.

**a, b, e, f** Keep the diagrams, 73-network fixed series, 36 forward and two reverse crossings, and the five-family transfer comparison.

## Supplementary figures

### figS1_descriptor_robustness.pdf

- **a** Replace the full 15-row stability matrix using [stability.csv](../../data/atlas_consolidated/figure_inputs/stability.csv). Match condition names to the existing operator and level, since CSV row order differs from the plot. Use n, families, raw_F, raw_I, adjusted_F and adjusted_I. For round plus clip at 2μ the four values are 0.349, 0.965, 0.431 and 0.938. The three large cells are 0.431, 0.938 and 0.938. The 25%, 50% and 75% prefix counts are now 329/147, 338/150 and 343/153.
- **b** Keep the domain bars.
- **c** Refresh the points using primary_propensity, degk_tb_mean and degk_classification. The counts are 53 additive, 32 inconclusive and 92 multiplicative. Use the four rows of propensity.csv. The baseline primary percentages are 19.0, 17.1 and 63.9, the expanded primary percentages are 16.0, 17.7 and 66.3. The strict rows retain their rounded values.
- **d** Use the intervals and sample sizes from Figure 1b above. Retain the separate neural benchmark.

### figB2_atlas_structural_geometry.pdf and figB3_atlas_timing_and_dynamics.pdf

Use the revised Figure 1d coordinates in every panel. In B2, reposition the region labels around their new point clouds. Panels b–i use descriptor_nodes, I5, I8, I2, I4, I1, I6 and I7 respectively. In B3, panels a–f use F2, degk_tb_mean with the primary eligibility mask, delta_mc, delta_2hop, twohop_residual and F3. Retain the unavailable markers and existing colour scales where the range still fits. Check 381, 177, 354, 354, 354 and 356 coloured observations.

### figS4_response_curvature.pdf

Refresh a and b using the Figure 2c table, including the 100μ counts of 105 networks and 91 families and the total of 2,093. Refresh c and d from responses.csv. At displayed precision the changed cells are

| Cohort | Hits | p | Earlier % | Revised % |
| --- | --- | --- | --- | --- |
| all | 3 | 0.02 | 67.2 | 66.9 |
| all | 4 | 0.02 | 61.9 | 61.6 |
| all | 4 | 0.10 | 66.1 | 65.8 |
| concentrated | 3 | 0.02 | 80.1 | 79.8 |
| concentrated | 4 | 0.02 | 73.5 | 73.2 |
| concentrated | 4 | 0.10 | 78.3 | 77.9 |

### figS12_alt_reference_models.pdf

- **a** Recalculate the four bars from [dominance](../../data/exp1_alt_reference_dominance.csv) at d_over_mu = 10. Use frac_native_dominates, frac_ref_dominates, frac_crossing and frac_identical. The native share for edge lifetime is 27.9%.
- **b** Use [benchmarks](../../data/exp1_alt_reference_benchmarks.csv), level family, subset all_eligible, target mc_r1_total_reach, d_over_mu = 10 and p = 0.20. Select contact_volume_dlnM, timing_plus_volume_cv, rank_spectrum_local_e1, exact_twohop_master and temporal_dmp_si.
- **c** Use the activity_redistribution rows of [the reference table](../../data/exp1_alt_reference_models.csv) at the same horizon and probability. Average within each of the 107 historical source groups. Use obs_dln_r1 versus pred_dln_master and pred_dln_dmp. Print DMP r = 0.943, MAE = 0.178 and two-hop master r = 0.792. Median absolute log volume change stays 0.000.
- **d** Use the same horizon and p = 0.20 as in the original plotting script. For each reference average within historical groups, then take the median and quartiles of obs_dln_r1, obs_dln_eff_r1, obs_dln_same_r2 and obs_dln_dist_r2. The −0.61 value corresponds to the distinct-partner series under activity redistribution. The earlier caption incorrectly specified 0.50.

### figS5_spreading_robustness.pdf

- **a, b** Refresh both scatterplots using delta_mc on x and delta_2hop or delta_sandwich_mid on y. The revised Mangal observation has x = +0.864. Use the Figure 3c table for the plotted statistics.
- **c** Use 145 forward, 10 reverse, 135 persistent acceleration, 32 persistent suppression and 32 multiple crossings.
- **d** Keep the fixed 73-network line and point labels. For the dashed line divide suppressed by available in [ladder.csv](../../data/atlas_consolidated/figure_inputs/ladder.csv). At 100μ the fraction is 70/97. This is a different denominator from the ordering and certificate panels.
- **e** Change both instances of 113 to **114**. Use [crossing_detection.csv](../../data/atlas_consolidated/crossing_detection.csv) with common_r for timing.

| Method | Precision % | Recall % | Balanced % | Time r | Factor |
| --- | --- | --- | --- | --- | --- |
| exact2hop | 74.5 | 84.2 | 77.7 | 0.781 | 1.19× |
| cap4 | 76.3 | 76.3 | 76.3 | 0.822 | 1.15× |
| dmp | 87.6 | 87.6 | 87.6 | 0.921 | 1.08× |

- **f** Sort by delta_mc again and plot lower and upper from network_panels.csv. Highlight 69 intervals excluding zero. For the horizon labels use 184/352 (52.3%), 69/354 (19.5%) and 32/105 (30.5%). The probability labels are 124/354 (35.0%), 69/354 (19.5%) and 73/354 (20.6%). Family means are 36/154 (23.4%).

## Unaffected artwork

Main Figures 4 and 5, the behavioural and biological figures, and the prospective, retrospective, wireless, WAN, Robotarium and encounter figures have no changes from this clock audit. After replacing the affected panels, export at their original dimensions, check label placement and rebuild the PDF. The current GitHub PDF and illustrations remain earlier snapshots.

## Export check

The text compiles to 106 pages. The existing PDF files for Figure 3, figS12_alt_reference_models and figS13_songbird_information_diffusion declare PDF 1.7, while this build targets PDF 1.5. This generates inclusion warnings. Choose PDF 1.5 compatibility when exporting updated panels, with fonts embedded. The songbird panel needs no scientific changes.
