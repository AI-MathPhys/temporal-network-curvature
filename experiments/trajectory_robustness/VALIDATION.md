# Reconstruction audit

## Inputs

The cleanup log contains 33 deleted files across these five releases. All six restored originals match both the pre-deletion lengths and the SHA-256 digests from the historical download manifest, totalling 22.96 GiB. Four smaller files had survived. Two new OpenSky files are listed separately. The three Dryad downloads required login and all 24 hourly state files returned 404. These 27 files are still missing. The [provenance table](SOURCES.md) identifies these gaps and the original records.

| Observation stream | Source check | Analysis boundary |
| --- | --- | --- |
| Zebrafish | 152 wild-type, 12 fgfr1a and 9 mecp2 recordings matched by unique experiment ID to 173 metadata rows. Frame indices contiguous. Both pectoral positions available in 415,823,957 of 435,959,827 frames. | Within-record only. No imputation by the analysis. 537,385 focal motion examples after completeness filters. |
| Cells | All 255 corrected files contain exactly three IDs, no repeated frame-ID pairs and all three nuclear positions at each of 23,129 frames. | 19,085 eligible reversal examples. Folds group the cell line and full numeric recording prefix together (79 groups). |
| OpenSky | 103,546 rows first observed that day, 97,109 with positive span ending that day, 62,079 with two four-character codes, 54,162 non-loops, 54,155 after deduplication on aircraft, ordered endpoints and both times. | 6,403 different airport codes. No aircraft identifiers retained in the output. Two independent executions of the benchmark reproduced every original result column across 18 tasks. |

## Checks

Run `python test_trajectory.py` for eight deterministic checks covering threshold chatter, censoring, persistence, directional entry, missing frames during subsampling, confirmation delay, the sharp bound, partial windows, direction and simultaneous events. The three-node deterministic cascade uses numerical tolerance for the library's floating-point two-hop recursion.

Run `python verify.py` to invert the published survival curves. Second differences multiplied by volume must recover an integer multiplicity histogram. The program checks the implied counts, total response, efficiency, maximizing capacity, recorded fold separation, held-out losses, flight volumes and bound classifications. With `--work` it additionally reads the reconstructed event tables and checks bounds, non-overlap, duration and every rank directly from re-counted complete pair-windows. A recording with zero detected onsets is retained.

The scripts never compare raw counts as if they came from different independent networks. The nested observations range from repeated windows in one flight day to multiple subjects within one recording. No physical coupling, force inference, controlled intervention or out-of-family prediction is claimed.
