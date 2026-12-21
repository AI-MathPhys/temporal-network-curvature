# Temporal Network Atlas v1.3.1

[Permanent DOI](https://doi.org/10.5281/zenodo.25033849) · [Manuscript](../../manuscript/) · [24 figures](../../figures/) · [Supplementary Data 1](../../supplementary_data_1/) · [Reproduce the analysis](../../experiments/atlas_corrections/) · [Figure status](FIGURE_UPDATES.md) · [Display coordinates and projection](../../data/atlas_consolidated/figure_inputs/fixed_reference/)

## What changed

The principal cross-network results survive the correction. **Mangal changes direction** at ten mean gaps and transmission probability 0.20. Excluding 14,146 undated records leaves 131,843 dated interactions involving 8,860 taxa. The simulated log contrast moves from −1.725 to +0.864, with a deterministic interval spanning zero. Sequential processing of simultaneous observations would give −1.042 instead. Across the 242 reference networks with this check, the correlation between conventions is 0.856 and the mean absolute difference is 0.159. The primary benchmark uses strict-time batching. Mangal now contributes six horizons, through 50 mean gaps. It drops out at 100 mean gaps. None of these changes affects the fixed 73-network comparison.

Citi Bike, Bluesky, GloBI and New York taxi data required a factor of 1,000 on the historical elapsed clocks. The conversion preserves ordering and ties. The [paired array checks](paired_clocks.csv) cover all 313,151,027 events and normalized gaps for 3,639 eligible individuals in the analysis blocks. The [17 eligible simulation conditions](simulation_comparison.csv) and 21 ladder estimates for those four records agree with the originals to within 10⁻¹⁰. Use current clocks for rates and fixed-duration analyses. Mangal and GloBI now form a separate ecological compilation category for individual clock summaries. Dates pooled across studies measure observation as well as biological activity.

| Estimate | Earlier | Revised |
|---|---:|---:|
| Nonredundant elapsed events | 5,818,370,433 | 5,818,356,287 |
| Characterized networks / families | 387 / 174 | 387 / 174 |
| Primary spreading networks / families | 354 / 154 | 354 / 154 |
| Multiplicative share, primary | 65.4% | 66.3% |
| Multiplicative share, rolling | 73.0% | 73.9% |
| Timing / structure stability at 2μ | 0.436 / 0.938 | 0.431 / 0.938 |
| Empirical ordering at 10μ, family weighted | 56.5% | 55.8% |
| Exact two-hop / midpoint / DMP correlation | 0.810 / 0.975 / 0.979 | 0.808 / 0.975 / 0.978 |
| Certified signs, network / family | 70 / 37 | 69 / 36 |
| Single forward transitions | 144 | 145 |
| Common timing matches | 113 | 114 |

The 69 certified network directions agree with simulation. The 73 fixed networks still show suppression rising from 23 to 58 across the horizon ladder. Excluding Mangal and GloBI together leaves 352 primary observations from 152 families, with correlations of 0.807, 0.976 and 0.979. All 774 UMAP coordinates in the separate full refit passed an independent refit with maximum absolute difference below 4.76 × 10⁻⁷. Mangal moves from R3 to R2. All other nine-region labels agree with the previous release.

## Data and access

Use [EVENT_COVERAGE.csv](EVENT_COVERAGE.csv) for the current split. Files and verified equivalents represent 2,577,453,259 of 5,818,356,287 elapsed events. The remaining 3,240,903,028 require original provider inputs. The 302 physical tables include alternate representations and contain 2,986,844,084 rows. Never sum overlapping representations to infer scientific coverage.

- [Access and reconstruction](DATA_ACCESS_AND_RECONSTRUCTION.md) and [deposit index](RELEASE_INDEX.md)
- [310-record redistribution review](REDISTRIBUTION_AUDIT.csv), [terms](DATA_LICENSES.md) and [credits for the 46 projections](V1_2_CREDITS.csv)
- [Clock corrections and inherited caveats](CORRECTIONS.md)
- [Scientific tables](../../data/atlas_consolidated/) and [cohort checks](../../data/atlas_coverage/)

## Reconstruction checks

The v1.3 kit completes the 17 outstanding historical builds across 6,251 input fingerprints and 2,844,987,228 historical output events. Fifteen records contribute to the characterized panel and 14 to primary spreading. The workbook now fills eight missing first-to-last event spans. Global Fishing Watch records a complete 2024 exposure window of 31,622,400 seconds. The observed start timestamps span 31,622,399 seconds, from second zero through the last second of that year. These are separate fields. The Delicious observation is characterized only. English Wikipedia edits and SNAP Ethereum exchanges are outside both panels.

Together with the earlier 293 checks this covers all 310 recipes, including all 256 provider-only records. Replays check the pinned input fingerprints, count, finite clock, span and array consistency. They establish that the historical normalizers run with the specified inputs. They cannot establish current access, redistribution permission, the accuracy of each source timestamp or byte equality of independently serialized output archives. Apply the v1.3 correction step after verifying the historical layer. The history and the corrected analysis remain separately identifiable.

See [all 310 checks](verification.csv), [the 17 completed checks](reconstruction_17.csv) and [the offline reconstruction kit](atlas_v12_reconstruction.zip). All 13 non-metadata [Global Fishing Watch arrays](gfw_array_check.csv) matched the frozen archives byte for byte. The archive prefix denotes the collection introduced in v1.2. Check the release version before combining files.
