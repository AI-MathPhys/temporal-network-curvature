# Corrections from version 1.0

Do not use the affected v1.0 event arrays or their derived results for inference. IMPORT_AUDIT.csv lists all 22 records processed by the common importer. The checks covered 54 pinned input assets and compared endpoints and times on 77,147,468 selected source events after stable sorting. This audit covers the common importer only.

## What changed

Nine [SocioPatterns](https://sociopatterns.org/datasets/) contact lists store time first. The earlier import read the third column as time. The corrected parser reads seconds and the two participants, retains repeated rows and ignores trailing attributes. Day files in the exhibition dataset share their original clock. The two [high-school deployments](https://sociopatterns.org/datasets/high-school-dynamic-contact-networks/) use different time origins and are supplied separately.

| Source | Events | v1.0 nodes | Corrected nodes | Distinct times |
|---|---:|---:|---:|---:|
| Workplace 2013 | 9,827 | 7,188 | 92 | 7,104 |
| Workplace 2015 (test) | 78,249 | 18,699 | 217 | 18,488 |
| SFHH | 70,261 | 3,906 | 403 | 3,509 |
| High school 2013 | 188,508 | 7,695 | 327 | 7,375 |
| High school 2011 and 2012 | 73,608 | 17,177 | 126 and 180 | 5,609 and 11,273 |
| Hospital | 32,424 | 9,518 | 75 | 9,453 |
| Hypertext 2009 | 20,818 | 5,352 | 113 | 5,246 |
| Exhibition | 415,912 | 87,067 | 10,972 | 76,944 |
| Primary school | 125,773 | 3,339 | 242 | 3,100 |
| SNAP MOOC | 411,749 | 7,047 | 7,144 | 345,600 |

The 2011 file has 28,561 rows including one self-contact and 498 timestamps off the nominal 20-second grid, counted by row. The source values are preserved. The 2012 file has 45,047 rows. Their times each start at zero in this edition. The catalogue reports sums across the two deployments. Do not join the years on node index, pool their timelines or treat the two files as independent study families.

[SNAP MOOC](https://snap.stanford.edu/data/act-mooc.html) has 7,047 users and 97 activities. The parser now uses disjoint namespaces for the two roles. Only its descriptors are distributed. All ten corrected records retain their source event counts.

## Scope of the replacement

The base feature calculation uses the Atlas estimator with seed 20260905 reset per corrected stream. Fields describing sampling identify estimates from up to 300,000 events. Corrected rows omit unrecomputed tail fits and sequence tests. Blank values mean unavailable. The base correction and the subsequent analysis extension have separate scopes. See the annex for the new fits, recovered conditions, corrections and outstanding limitations. The full collection of 173 historical benchmark files remains in v1.0. The updated analysis archive includes selected aggregate inputs and identifies the corrected populations in Supplementary Data 1. Use sheets 04, 05 and 21–25 for current eligibility, the coverage audit and recovered horizons.

Six SocioPatterns sources move to the CC0 archive. Two more lack an explicit licence version and the IVS redistribution basis remains unresolved. These three event files are withheld. EuPPollNet now credits all five deposit creators. SOURCE_CREDITS.csv details all 27 reviewed entries, including nine NOAA partitions.

## Elapsed-time inventory

The [Dryad robot swarm](https://doi.org/10.5061/dryad.zcrjdfnj3) contributes **147,018 events on 840 nodes**. The catalogue had retained 239,631 events and 73,531 nodes from an earlier parse. The corrected parser uses the source delimiter, trial clocks and deduplicated runs. This reduces the inventory by 92,613 events to **5,818,370,433**. The rounded 5.82 billion and the results for 387 networks are unchanged. The structural descriptors and UMAP already used the corrected stream. Robotarium is a separate experiment.

Supplementary Data 1 reports this total on the overview and sheets 02, 03 and 15. In EVENT_COVERAGE.csv, sum verified_elapsed_contribution to reproduce it. The columns original_record_events and paper_elapsed_contribution preserve the earlier accounting for comparison. The separate total of 6,032,937,831 includes successful SOL transfers on a slot clock.
