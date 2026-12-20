# Supplementary Data 1 validation

The revised workbook passed all 25 table comparisons, cohort and family weight checks, source joins and 8,207 hyperlink target checks. Run python validate.py in this directory. The workbook SHA-256 is 64eca9de9fee0dbd2686f4e13f6140bb5c40dd2cb72536bcfcdff81c04a7d409.

The current inventory contains 5,818,356,287 nonredundant elapsed-time events. It includes 131,843 dated Mangal records. The 14,146 undated rows remain in the raw resource inventory. The earlier Dryad swarm correction removed 92,613 duplicated counts. The 387 structural observations, 354 primary spreading observations, 177 primary propensity observations and 220 rolling observations remain the same.

## Historical review

The material below records the earlier validation snapshot and its known issues. Its values and outstanding issues apply only to that snapshot. For the current release use [the correction report](../docs/atlas_v1.3/) and the CSVs alongside the workbook.

The published counts below agree with the reconstruction. Each workbook table was compared cell by cell to its UTF-8 source, including 8,125 external link targets. Eight frozen headers, seven filtered tables, sheet order, first sheet, overview totals, error cells, row keys, joins, eligibility masks and family weight sums were checked. The dictionary describes 265 fields. No scientific experiment was rerun.

| Population or measurement | Reconstructed | Reference |
|---|---:|---:|
| Archive labels in resource | 136 | 136 |
| Scientific domains | 10 | 10 |
| Master records | 1,541 | 1,541 |
| Resource records | 1,537 | 1,537 |
| External corpora | 4 | 4 |
| Canonical families | 289 | 289 |
| Mirror labels including composite | 511 | 511 |
| Resource mirror units after removing composite | 507 | 507 |
| Processed arrays | 1,371 | 1,371 |
| Local streams | 396 | 396 |
| Local families | 176 | 176 |
| Raw resource events | 7,470,416,255 | 7,470,416,255 |
| After composite and mirror removal | 4,784,276,270 | 4,784,276,270 |
| Strict nonredundant inventory | 4,701,913,086 | 4,701,913,086 |
| Family marginal fits | 167 | 167 |
| Individual clock families | 153 | 153 |
| Coarsening families | 87 | 87 |
| Native higher-order observations | 42 | 42 |
| Statistically ineligible | 22 | 22 |
| Incompatible representations | 11 | 11 |
| Computationally unresolved | 7 | 7 |
| Structural geometry observations | 381 | 381 |
| Structural geometry families | 169 | 169 |
| Primary propensity observations | 172 | 172 |
| Primary propensity families | 99 | 99 |
| Strict propensity observations | 120 | 120 |
| Strict propensity families | 84 | 84 |
| Multiplicity observations | 348 | 348 |
| Multiplicity families | 149 | 149 |
| Primary spreading observations | 341 | 341 |
| Primary spreading families | 142 | 142 |
| Four or more horizons observations | 325 | 325 |
| Four or more horizons families | 140 | 140 |
| All eight horizons observations | 66 | 66 |
| All eight horizons families | 63 | 63 |
| Observation robustness observations | 347 | 347 |
| Observation robustness families | 158 | 158 |
| New-family generalization observations | 72 | 72 |
| New-family generalization families | 67 | 67 |

## How the counts fit together

- The archive sheet retains 136 resource labels and four separately tagged external source descriptions. One label need not be a distinct institution. The four corpora are outside the resource event count.
- The master table has 511 mirror labels. One is a composite with 28,452,583 events. The composite has a provenance label but no analytical family. The resource has 508 mirror labels including this composite and 507 after it is removed.
- The 1,537 records have 287 distinct provenance labels including the composite. Excluding it gives 286 analytical resource families. The external IBL benchmark shares its family and mirror key with an existing listing. Adding four external benchmarks therefore adds three distinct families, giving 289 overall. The separate 3,568,340,372-event sum uses verified counts for resource primary rows. IBL has an external primary and no additional resource count.
- **Rounding in Figure 1c and B2.** The family-weighted inconclusive share is 16.352716% or 16.4% to one decimal place. The figure, prose and expanded primary table row now use independent rounding. The percentages sum to 100.1%. No classifications were changed.
- **Separate event file warning.** Three direct SocioPatterns files have timestamp and node columns inconsistent with the provider specification. None is a selected Figure 1 record, a family primary or a contributor to the strict inventory. See the [source review](TWELVE_SOURCE_REVIEW.md) before using event files.
- Group maxima exclude mirrored projections even if several records tie. To allocate each maximum to a unique row, the supplement breaks equal-count ties alphabetically by record ID. This is bookkeeping only. The two overlapping platform families contribute their largest mirror unit each, reducing the intermediate total by 82,363,184. This is a conservative inventory convention. It does not identify every distinct physical event or recover all disjoint shards.
- The 1,371 processed arrays count includes the composite. Availability refers to the local analysis snapshot. Of 176 available families, four have incompatible boundaries and three fail size criteria. The 167 pooled family fits use primary records independently of geometry. They comprise 92 lognormal, 54 Pareto, 15 Weibull and six gamma classifications. The individual-fit table has 153 successes, 19 families without eligible entities and four load failures.
- The strict-time comparison at 10μ and transmission probability 0.2 has six timeouts and one pair-operation limit. The 341 completed observations comprise 76 original matched observations, 193 additional observations in known families and 72 in previously unevaluated families. Horizon membership uses completed evaluations, including partial histories where recorded.
- Each eligible family has total weight one within each cohort. Weighted multiplicative and additive shares are 66.0% and 17.7% for primary propensity and 68.1% and 19.8% for strict propensity. Region labels and overall embedding coordinates are descriptive.
- Missing input counts remain blank on 166 resource records. Missing support is not imputed. Node definitions are documented on 867 rows and original retrieval links on 1539. Catalogue citations may be repository listings. The source pages for the two external studies without direct links and remaining contributor credits require author review. Neither the structural analysis nor a bibliographic listing establishes redistribution rights.

The manuscript comparison uses [Methods and Supplement B](https://github.com/Aurelien-Pelissier/tn-atlas-latex/blob/d1a6875fc7b405a81c297247cb2c6f0375d576ea/main.tex). Exact raw and intermediate counts come from the [event accounting audit](https://github.com/AI-MathPhys/temporal-network-curvature/blob/57263138f4c6fd11c50e55843a709f628fd2bc29/data/val2_event_accounting_audit.json).
