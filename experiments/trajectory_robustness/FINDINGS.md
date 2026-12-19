# What survives a change of encounter rule?

**Scientific assessment.** These supplementary results strengthen the observation argument. Small changes in measurement can alter the relative efficiency and total yield of the same local response in different ways. A large change in the spectrum need not give a large gain in forecasting movement. The results do not establish a new physical mechanism. None changes the primary Atlas population, headline counts or release.

## Recorded pairs and triplets

The primary rule identified 366,615 fish and 619 cell episodes with observed starts across complete recordings, including incomplete final windows. The table uses only full 120-second fish or 120-minute cell windows. It pools counts within a recording, pair and window before accumulating the spectrum. The primary radii are 5 cm and 25 µm.

| System and radius | Onsets | Maximum tail gap from primary | Maximizing capacity | Single-hit efficiency | Total yield |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fish 2.5 cm | 112,654 | 0.30638 | 6 | 0.10581 | 11,919.4 |
| Fish 5 cm | 364,589 | 0 | — | 0.06215 | 22,660.7 |
| Fish 7.5 cm | 286,870 | 0.14041 | 11 | 0.07563 | 21,697.0 |
| Cells 15 µm | 301 | 0.00305 | 1 | 0.19947 | 60.04 |
| Cells 25 µm | 586 | 0 | — | 0.19959 | 116.96 |
| Cells 35 µm | 637 | 0.00710 | 1 | 0.19987 | 127.32 |

For fish, a smaller neighbourhood yields fewer onsets and a higher single-hit efficiency. A clipped response at rank six realizes the entire 0.30638 difference over normalized concave kernels. Raising the persistence minimum to one second gives a gap of 0.25386. Sampling at 20 Hz gives 0.01342. The 7.5 cm comparison technically crosses at 120 seconds, but the largest opposite tail gap is only 0.00000223 at rank 39. It disappears at 60 and 240 seconds. This is weak evidence for a reproducible crossing.

**Censoring matters.** In a post hoc check restricted to episodes with both ends observed, the 2.5 cm gap is 0.32927. Treating all fragments, including those starting at recording boundaries or after a missing position, as new bouts gives 0.31082. For 7.5 cm the corresponding values are 0.13585 and 0.00904. The broader rule admits many more left-censored fragments. Neither convention recovers unobserved trajectories.

For cells only six of 586 primary onsets were beyond the first rank. Even the largest discrepancy in the tested grid (20-minute sampling) was 0.01427. Sparse repeats constrain how much efficiency can vary despite a twofold change in volume.

## Future movement

Five-fold held-out comparisons used 537,385 fish heading changes across 173 recordings and 19,085 cell reversals from 255 recordings in 79 groups. The outcome was measured later on the same tracks. Positive numbers below are relative reductions in recording-averaged MSE. Brackets give paired 95% percentile intervals conditional on fitted predictions.

| Additional information | Fish | Cells |
| --- | ---: | ---: |
| Continuous geometry beyond motion and experimental state | 3.415% [3.162, 3.675] | −0.084% [−0.195, 0.020] |
| Primary encounter history beyond continuous geometry | 0.207% [0.121, 0.286] | 0.054% [−0.049, 0.158] |
| Count and saturation beyond any encounter | 0.166% [0.104, 0.224] | 0.018% [−0.021, 0.056] |

The small fish gain is consistent with residual predictive information in recent encounters. The cell results are inconclusive. Temporal smoothing, missingness and persistent state can contribute. There was no independent boundary or physiological assay.

A separate exploratory coordination check matched recordings with measurable events at all three radii. At 15, 25 and 35 µm, the mean change in pair displacement cosine was −0.226, −0.122 and +0.132 in 42 MCF-10A recordings and +0.095, −0.169 and −0.131 in 89 MDA-MB-231 recordings. The changing sign and changing subset of episodes caution against inferring contact inhibition from proximity.

## Directed airport events

Data from [The OpenSky Network](https://www.opensky-network.org), [June 2022 flight list](https://doi.org/10.5281/zenodo.6797232). First and last messages bracket observations. The 54,155 distinct legs retained for 27 June use inferred airport codes. Only [isolated fragments](VALIDATION.md#opensky-coverage) of the separate state-vector series survived. We excluded them from the analysis. No physical travel, communication or proximity claim follows from instantaneous SI on these edges.

* **Fixed bins.** Flooring first reception to five minutes leaves every midnight-aligned hourly route count unchanged. Last versus first reception yields a maximum gap of 0.000462. This equality under rounding follows from bin alignment.
* **Matched source-windows.** Six horizons fit within a day. At 50 mean positive primary node gaps (84,964 s), last versus first gives a gap of 0.000833. Native simulated SI reach falls by 116.47 airports. Relative to five permutations, shifts are +16.71 at first reception and −98.29 at last reception. All five shuffles agree on each of those signs. Both analytical intervals straddle zero. At five mean gaps the point estimates also differ in sign but vary across shuffles.
* **Stability.** Compared with first reception, the last-reception clock preserves four of six native-versus-shuffled ordering classifications and four of six SI signs. Rounding preserves three classifications and all six signs. First sign reversals interpolate to 5.13, 3.06 and 5.31 mean gaps for first, last and rounded clocks. These estimates are reference-sensitive. Only the rounded one-gap task is certified positive, so no primary certificate was available to test for retention.

Near-day windows overlap heavily and are sensitive to day boundaries. These checks illustrate the distinction between local efficiency and ordered paths for one observed day. See [protocol](PROTOCOL.md), [source limitations](SOURCES.md) and [validation](VALIDATION.md).

## Proximity between flights

An independent reconstruction on the [EUROCONTROL PRC selection](proximity/README.md) used 1,705 same-day flights from OpenSky. The primary rule yielded 591 observed starts in 553 pairs. Removing the exit margin yielded 640 in 556 pairs. Although the number of distinct pairs changed little, the number of repeat onsets within pair-hours rose from 26 to 70. The resulting gap of 0.06538 exceeded the change from either alternative radius. This is a sensitivity result for a selected sample, with no proximity inference from airport edges or incomplete archive fragments.

## Light-driven swimmers

The [recovered *Euglena* recordings](particles/README.md) show how an exit rule changes the number of apparent returns. Removing the 8 µm exit margin raised the repeat share in 50-frame windows from 0.74% to 3.27%. Much of the observed increase in heading alignment also occurred after reflecting one member of each pair across the transverse midline. The residual depended on the displacement cutoff. In 557,998 held-out forecasts, adding counts and a saturating transform beyond any recent encounter reduced mean squared error by 0.0068% (paired 95% interval −0.0036% to 0.0167%). These tracks provide little evidence for a repeat-specific predictive gain.
