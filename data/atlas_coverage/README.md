# Temporal Network Atlas coverage audit

19 December 2026  ·  Original Atlas revision `58513d338bc3c6d5a379e0f8608331ff2f7e7d4c`

[Supplementary Data 1](../../supplementary_data_1/) · [Reproduction instructions](../../experiments/atlas_coverage/) · [Updated trajectory results](../atlas_consolidated/)

**Recommendation.** Keep the original 177-network analysis as the primary result and report the 220-network rolling analysis alongside it as a sensitivity check. A common prospective protocol could use the rolling design. Here we chose it after seeing the original support shortfalls. The result applies to recurrent groups with enough history to compare competing models. Extending that inference to all 387 would require a model for previously unseen groups.

## What changed

| Panel | Networks | Families | Gained vs original | Lost vs original | Multiplicative | Additive | Inconclusive |
|---|---:|---:|---:|---:|---:|---:|---:|
| Original | 177 | 103 | 0 | 0 | 65.35% | 16.99% | 17.66% |
| Original strict | 125 | 88 | 0 | 52 | 67.32% | 18.86% | 13.82% |
| Single chronological test, cap 5,000 | 174 | 104 | 6 | 9 | — | — | — |
| Single chronological test, cap 20,000 | 191 | 105 | 18 | 4 | — | — | — |
| Five tests, pooled thresholds alone | 231 | 111 | 56 | 2 | 73.30% | 18.44% | 8.26% |
| **Five tests with repeated support** | **220** | **106** | **46** | **3** | **72.99%** | **18.37%** | **8.64%** |
| Five tests with repeated support, strict | 158 | 93 | 10 | 29 | 75.55% | 18.94% | 5.51% |
| Original labels plus qualifying additions | 223 | 108 | 46 | 0 | 64.68% | 17.08% | 18.23% |

Shares give each represented family equal total weight, divided among its eligible networks. The single-test rows measure support. Only their additions were rescored. The last row mixes methods and illustrates composition alone. Use neither the union nor an individually chosen best window as a uniform result.

The repeated-support protocol covers **56.8% of networks and 60.9% of families**, up from 45.7% and 59.2%. Five families enter and two leave. All 46 additions are dyadic. Forty are Wikimedia editions and one is Super User, from an already represented Stack Exchange family. Of the five newly represented families, honeybee forager removal and soc-bitcoin favor multiplicative propensity, Global Biotic Interactions favors additive propensity, and Chess and MyKet remain inconclusive. Across all 46 additions the raw counts are 21, 15 and 10 respectively. Ten additions also pass the strict thresholds, nine Wikimedia editions and Global Biotic Interactions.

Three prior qualifiers fall out. The first timestamp in the hep-ph citation stream fills the prefix budget, leaving no complete test. Javanese Wiktionary reaches 0.390% coverage. Ant colony 4 has 31 eligible timestamps, with only one period reaching ten. Consequently the rolling panel has no representative of the scientific and cultural domain. The two lost families are hep-ph and the Mersch ant colonies. Wikimedia remains represented. The full scientific population should therefore remain visible.

## Why the 210 failed

| Original status | Excluded | Recovered with repeated support |
|---|---:|---:|
| Scored but below one or more gates | 95 | 43 |
| Fewer than two recurrent training groups | 39 | 0 |
| No eligible held-out events | 38 | 3 |
| Fewer than 300 valid events | 19 | 0 |
| Too few distinct timestamps | 12 | 0 |
| Fewer than two groups with estimable participant clocks | 7 | 0 |
| **Total** | **210** | **46** |

Of the 95 scored cases, 37 missed coverage alone, 8 event count alone and 12 timestamp count alone. The remaining 38 failed multiple gates. In total 70 missed coverage, 44 missed event count and 41 missed timestamp count, counting overlaps. The median scored exclusion had 0.209% coverage, 68 scored events and 29 timestamps. The [exclusion review](exclusion_review.csv) gives every joint failure. A blank score means it was unavailable or outside the scoring panel. A qualified inconclusive result is a genuine result.

The 164 original exclusions still outside the repeated-support analysis include 4 with an empty time-safe prefix, 19 with too few valid events, 38 lacking repeated groups, 10 lacking fitted groups and 22 without a qualifying test event. Another 71 miss quantitative gates, including 10 that pass all pooled thresholds but lack a second well-supported period. Four empty prefixes warrant a separate future test using a larger complete-time window for all streams. No artificial within-timestamp ordering was introduced.

**Selection is substantial.** Original qualifiers versus exclusions have median tie recurrence 0.525 versus 0.284, median distinct block timestamps 47,635 versus 4,645.5, and median burstiness 0.728 versus 0.542. These are unweighted network medians. Wikimedia accounts for 96 exclusions and Amazon reviews for 26. In the latter, 23 lack recurrent training groups, two have no eligible test events and one lacks fitted groups. More candidate slots cannot create recurrence. The higher-order count stays at 25 of 42. Only 9 of 46 commerce networks pass the rolling rule, compared with 148 of 221 human social networks.

Of the 210 exclusions, 37 passed some previously archived sensitivity setting. Twenty of those pass the repeated-support rule. Selecting the best archived setting separately for each network would reward multiple tries, and the number of tries differed by source. See [historical sweeps](historical_sweeps.csv).

## How stable is the claim?

- On the **same 174 networks from 101 families**, the multiplicative share changes from 65.66% to 74.58%. The rise reflects changes in the comparison itself. Adding the 46 while keeping original labels yields only 64.68%.
- Of those 174, 134 keep their classification, 32 move into or out of inconclusive and 8 switch directly between models. The eight are Korean, Kurdish, Malay, Swedish, Thai and Ukrainian Wiktionary, NYC taxi trips and OULAD FFF 2014J. See [transitions](overlap_transitions.csv). The direction of the mean score changes in 24 cases including inconclusive ones.
- With a chronological block bootstrap, the family-weighted multiplicative share is 64.35% originally and 69.17% under rolling tests. Removing Wikimedia entirely gives 65.69% and 73.33% under timestamp resampling. Family bootstrap intervals for the original and rolling timestamp-based shares are 55.6–74.1% and 64.2–81.2%. These describe between-family uncertainty conditional on estimated labels. They do not test a paired difference.
- Under the rolling rule **121 of 220** networks favor multiplication, 72 favor addition and 27 are inconclusive. The family-weighted share of 72.99% is different from the raw network share of 55.0%. Use the weighting explicitly in any caption.

## Recovery of interrupted horizon calculations

All 23 partial trajectories reached the original four-horizon requirement. They add nine represented families to that analysis. The completed eight-horizon subsample gains five observations from four previously unrepresented families. The underlying 387 observations do not change.

| Disposition across the 23 affected networks | Network and horizon pairs |
|---|---:|
| Existing measurements retained | 50 |
| Additional measurements | 86 |
| Observation span too short | 41 |
| Fewer than four matched windows | 7 |
| Total | 184 |

The 93 missing settings with sufficient span went through the original window selection. Seven lacked matched windows, including the four longest SOMAR Blue Start horizons. Estimates are absent for all unsupported settings. The elapsed-time guard and operation guard were increased for the interrupted work. The transmission probability, block selection, strict timestamp convention, three shuffles, simulation schedule, seeds and crossover definition were held fixed. The primary spreading experiment at ten mean gaps is a separate calculation.

All 86 new estimates passed the numerical checks. The bounds certified suppression in 26 and acceleration in two. All 28 agreed with the simulated direction. For the remaining 58 the bounds did not determine the sign. Four numerical flags in the earlier horizon data remain visible in the source tables.

### What changes scientifically

On the [fixed eight-horizon panel](../atlas_consolidated/trajectory_regimes.csv), four of the five additions show persistent suppression and one switches from suppression to acceleration. A single transition from acceleration to suppression remains the most frequent pattern, falling from 36 of 68 (52.9%) to 36 of 73 (49.3%). It is now below half by both network count and family weighting (49.1%). The other classifications are 19 persistently suppressed, eight persistently accelerated, eight with multiple crossings and two with a single reverse transition.

For those same 73 networks, [suppression](../atlas_consolidated/figure_inputs/ladder.csv) rises from 23 of 73 (31.5%) at one mean gap to 58 of 73 (79.5%) at 200 mean gaps. This comparison holds network composition fixed. Long observation spans and matched windows select which networks can enter. The larger 354-network analysis uses all available horizons and its composition varies with horizon. The number with forward crossings shared by the simulation and all three models increases from 109 to 113 in the [timing comparison](../atlas_consolidated/crossing_detection.csv).

| Public table | Contents |
|---|---|
| [Recovery by network](horizon_recovery.csv) | Old and new counts, analysis block, evaluated multiples and crossing summaries for each affected network. |
| [All 184 settings](attempts.csv) | Original, added or unsupported, with sample sizes and numerical checks for the additions. |
| [Additional measurements](additional_curves.csv) | Only the 86 new estimates. Append to the corrected historical curves on the unique network and horizon keys. |
| [Trajectory classifications](recovered_crossovers.csv) | Replacement summaries for the 23 previously unresolved networks. Historical inputs remain unchanged. |
| [Current estimates](../atlas_consolidated/trajectory_classifications.csv) | All eligible trajectories after correction, expansion and recovery. |
| [Trajectory frequencies](../atlas_consolidated/trajectory_regimes.csv) | Prior panel, recovered observations and current panel, with raw and family-weighted shares. |

## Atlas populations and common-sample check

The registry contains 289 source families. Of the 174 with characterized networks, 169 support a marginal fit and 155 support individual clocks. Three additional timing sources (GWTC, LBNL PMU and the entanglement delivery stack) contribute to both timing analyses, giving 172 and 158. The five characterized families without marginal fits are DAWN, Elliptic Bitcoin, Flickr growth, weaver social and TGB flight. The [family ledger](family_ledger.csv) records all 289, including the separate 86-family coarsening panel.

Observation robustness includes 353 networks from 163 families. Of the other 34, 23 are small streams and 11 have invalid time support or mean gap. Spreading and multiplicity cover 354 networks from 154 families. The 33 spreading exclusions comprise 11 with too few timestamps, 10 with short spans, seven with too few events, three with too few valid windows and two with too few nodes. The [horizon recovery](horizon_recovery.csv) extends the four-horizon panel from 331 networks in 145 families to 354 in 154 families. The complete panel increases from 68 networks in 64 families to 73 in 68 families. These are the same 387 characterized networks. No new dataset enters the Atlas.

For a common sample require network eligibility for robustness, spreading, multiplicity and the specified propensity panel, plus a family marginal fit and a family clock estimate. A family's timing representative can differ from its eligible network. The first row retains each analysis's own maximum sample.

| Sample | Networks / families | Timing stability | Structural stability | Two-hop r | Sandwich midpoint r | DMP r |
|---|---|---:|---:|---:|---:|---:|
| Full eligible panels | Varies | 0.436 | 0.938 | 0.810 | 0.975 | 0.979 |
| Original common sample | 171 / 97 | 0.527 | 0.911 | 0.792 | 0.961 | 0.976 |
| Rolling common sample | 215 / 101 | 0.483 | 0.905 | 0.807 | 0.963 | 0.972 |
| Eligible under both | 169 / 96 | 0.525 | 0.908 | 0.800 | 0.962 | 0.976 |

Stability uses median family-weighted Spearman correlations over eight timing and nine structural descriptors after rounding and duplicate clipping at twice the mean positive node gap. Size adjustment is refitted within each sample. The last three columns compare predictions against the Monte Carlo contrast with family-weighted Pearson correlations. Structural stability exceeds timing stability in every comparison. Both refined spreading predictions retain correlations above 0.96. On the 96-family intersection the marginal wins are 50 lognormal, 41 Pareto, two gamma and three Weibull. Restriction loses nearly half the marginal-fit families and changes their composition.

## Protocol and limitations

See [audit plan](../../experiments/atlas_coverage/PROTOCOL.md) and [reproduction notes](../../experiments/atlas_coverage/). The support checks used the first million source events at most, ending before any cut timestamp. For each rolling test, the first 30–70% in cumulative ten-point steps train the models, the next 20% update ages, and the next 10% are held out. Test windows do not overlap. All boundaries move to the start of a timestamp. Candidate sets use training data only. A group must occur three times, every member needs six distinct training timestamps, and each group size needs at least two candidate groups. Failed folds contribute their test denominator. No outcome or significance was used to admit a network.

The pooled gates remain 0.5% coverage, 50 eligible events and 20 eligible timestamps. The repeated-support rule additionally requires ten eligible timestamps in each of at least two test periods. The strict tier uses 2%, 100 and 50 with the same repeated-support requirement. The new comparison uses a 20,000-group cap, the existing degree-matched likelihood and every eligible event. It averages within timestamps first. The original comparison used selected, often densest, windows and could thin large sets of eligible events. Changing windows, training histories, candidate normalization and scoring density together prevents attributing the effect to one change. The shared training histories and temporal dependence limit the bootstrap interpretation. The two approaches use the same observed data and provide no independent replication.
