# Which flowers benefit from the next visit?

[Supplementary figure](../../figures/pollination/pollination_evidence.pdf) · [Result tables](../../data/pollination/) · [Analysis plan](DESIGN.md) · [Earlier intervention work](../response_control/)

**Recipient class improves prediction. The allocation advantage remains uncertain.** This is a reanalysis of archived measurements. None of the proposed management strategies was applied to a farm.

![Blueberry prediction and dose contrasts](../../figures/pollination/pollination_evidence.png)

## Main comparison

We selected the largest and smallest one-to-three visit gains from 561 flowers on 125 plants in 2017. The choice gave three visits to Snowchaser and one to Blue Rose. A test on 668 flowers from 69 previously unseen plant keys in 2018 supplied the following cell means. Only the indicated cultivar and dose cells enter each sum.

| Snowchaser and Blue Rose | Visit total | Estimated fruits per pair | Chosen minus alternative, 95% plant interval |
|---|---:|---:|---:|
| 3 and 1, selected earlier | 4 | 1.557 | — |
| 1 and 3, same histogram | 4 | 1.364 | +0.193 [−0.406, +0.728] |
| 2 and 2, same volume | 4 | 1.728 | −0.171 [−0.566, +0.302] |
| 3 and 3, extra supply | 6 | 1.578 | −0.021 [−0.121, +0.085] |

The selected direction transferred against its reverse. Both equal allocation and additional supply scored higher. Uncertainty spans zero for all three differences. In the data pooled over years, the Snowchaser contrast between three visits and one shrank from 24.4 to 2.4 percentage points after matching plant and day. Only 37 of 97 flowers contributed to the latter comparison. Selection into matched strata can itself change the estimates.

A separate sensitivity search selected five visits across three cultivars to retain at least 95% of the yield at nine visits. Its estimated retention dropped from 97.8% in training to 86.4% on new plants. These data do not support a guaranteed saving.

## Information and evidence

- **Blueberry fruit set.** Eight plant-grouped folds included 1,304 flowers. Adding cultivar intercepts to a log-count curve reduced Brier error from 0.2267 to 0.1367. Cultivar-specific slopes scored 0.1369. The six blocks each contained one cultivar. Block and cultivar effects are partly confounded.
- **Order.** All 214 timing records refer to flowers already in the larger dataset. Among the 51 weighed mixed-visitor flowers, only nine had unordered visitor counts represented with both starting identities. No such pair shared a plant. Adding first identity and its interaction with total duration reduced leave-plant-out error from 0.528 to 0.514 g, with a paired interval for the change of −0.047 to +0.026 g. Count alone scored 0.505 g.
- **Apples.** The archived visit treatment contained 423 final fruit outcomes and 270 seed records. We collapsed 298 stigma measurements per assay to 65 flower means. No fruit set followed the 58 single-visit observations. At doses 1, 3 and 5 only one farm contributed a nonzero 2018 fruit contrast between 3+3 and 1+5. There is too little support for choosing competing management policies by endpoint.
- **Restoration.** The eight sites supplied 64 networks, 503 plant-by-site-by-month rows and 12,235 recorded visits. The workbook omits linked reproductive outcomes. Months are repeated observations within sites. We report visitation and observed partners without imputing fruit set.
- **Time convention.** The active Stage 2 call path uses full timestamp batches. All 324 small cases agreed with an independent strict-time oracle, whereas the event-wise helper differed in 36. This targeted implementation check leaves the v1.3 benchmark unchanged.

## Data provenance

External input files remain at the providers. The download script checks SHA-256 for each file and stops on changes. The references below cover the six files actually used.

| Source | Records and handling |
|---|---|
| [Kendall et al., Dryad](https://doi.org/10.5061/dryad.tmpg4f4wj) and [open Zenodo mirror](https://zenodo.org/records/3987488) | Multiple-visit fruit-set CSV. Use the parent year and block, row and plant number across years. Separate 769 zero-visit records including 18 with no explicit UP label. Omit seven missing plant numbers. Preserve the recorded FS outcome and check exclusion of eight conflicting weights in the full archive. |
| [Kendall et al., priority effects](https://doi.org/10.1016/j.baae.2022.02.009) and [authors' data snapshot](https://github.com/liamkendall/berrymixer/tree/1de2c1da31ece2cc1e20e0a3d0885044a201ed10) | Link by Tag and verify all ordered visitors and outcomes. The secondary year differs in 56 cases. One date conflicts with the parent year. Two nominal TVN values differ from the occupied visitor slots. Use the verified sumvisits and test sensitivity to the date conflict. |
| [Stavert et al., Figshare](https://doi.org/10.6084/m9.figshare.13023224.v1) and [paper](https://doi.org/10.1038/s41598-020-73637-5) | Fruit-set, seed-count and survival files. The endpoints have different denominators. No row-order joins. Normalize farm name case before splitting. |
| [Kaiser-Bunbury et al., Interaction Web Database](https://www.ecologia.ib.usp.br/iwdb/html/kaiser-bunbury_et_al_2017.html) and [paper](https://doi.org/10.1038/nature21071) | First two workbook sheets. Verify identical keys and interaction support between counts and standardized frequencies. The ten focal taxa use workbook codes including Canthium_b for Pyrostria bibracteata and Timoneus for Timonius flavescens. |

The [2014 raspberry article](https://doi.org/10.1111/1365-2664.12325) lists supporting field characteristics and model summaries. We could not verify a downloadable raw outcome table. A later phenology study has different provenance. It was excluded. A direct restoration test needs the original sampled flowers and fruits by species, site, period and observation unit, with effort and any sex-specific weighting. The raspberry test needs matched visitation, flower damage, pollen and drupelets with field and sampling identifiers. No authors were contacted.

## Reproduction

Run from the public repository root with Python 3.12 and curl. Use a separate input directory outside the repository. The numerical environment used NumPy 2.5.1, pandas 3.0.5, SciPy 1.18.1, scikit-learn 1.9.0, openpyxl 3.1.5 and Numba 0.67.0. The vector figure used ReportLab 4.4.9. The PNG preview uses Poppler.

```sh
python experiments/pollination/sources.py ../pollination-inputs
python experiments/pollination/study.py ../pollination-inputs
python experiments/pollination/sensitivity.py ../pollination-inputs
python experiments/pollination/matching.py ../pollination-inputs
python experiments/pollination/timing.py
python experiments/pollination/verify.py
python experiments/pollination/figure.py
pdftoppm -singlefile -scale-to 1300 -png figures/pollination/pollination_evidence.pdf figures/pollination/pollination_evidence
```

The aggregate verifier works without downloaded data. Scripts regenerate their corresponding tables. The first analysis plan was set after checking file structure and outcome support. The budget threshold, coarsening, flexible comparisons and within-plant matching are exploratory follow-ups. These results are separate from the released Atlas populations.
