# Reconstruction audit

## Inputs

Nine restored files match the original lengths and SHA-256 digests, totalling 24.57 GiB. Four smaller files survived. Of 33 deleted originals only the 24 hourly OpenSky archives remain unavailable in full. The additional flight list, licence and PRC sample have separate provenance. See the [source table](SOURCES.md).

| Observation stream | Source check | Analysis boundary |
| --- | --- | --- |
| Zebrafish | 152 wild-type, 12 fgfr1a and 9 mecp2 recordings matched by unique experiment ID to 173 metadata rows. Frame indices contiguous. Both pectoral positions available in 415,823,957 of 435,959,827 frames. | Within-record only. No imputation by the analysis. 537,385 focal motion examples after completeness filters. |
| Cells | All 255 corrected files contain exactly three IDs, no repeated frame-ID pairs and all three nuclear positions at each of 23,129 frames. | 19,085 eligible reversal examples. Folds group the cell line and full numeric recording prefix together (79 groups). |
| OpenSky | 103,546 rows first observed that day, 97,109 with positive span ending that day, 62,079 with two four-character codes, 54,162 non-loops, 54,155 after deduplication on aircraft, ordered endpoints and both times. | 6,403 different airport codes. No aircraft identifiers retained in the output. Two independent executions of the benchmark reproduced every original result column across 18 tasks. |
| Light-driven *Euglena* | Six of six SHA-256 matches. Nested integrity checks passed for all 29 experimental CSVs and 109 simulation tables. The 28 coordinate files have unique spot IDs and consecutive within-parent times. | One aggregate file excluded. Two executions reproduced all eight [F6 tables](particles/results) byte for byte. A separate brute-force implementation checked all 10 rules in both geometries on 35 synthetic datasets. |
| Transition1x | The HDF5 file contains 10,073 reaction paths and 9,624,594 configurations. The training, validation and test sets contain 9,561, 225 and 287 paths respectively. They partition the full set by molecular formula and reaction ID. Positions and forces have matching shapes. | Catalogue only. No optimization step enters an analysis as an elapsed time. |

## Reproduction from the original inputs

A fresh run on 19 December 2026 used separate output directories. We checked all nine inputs used for reconstruction and catalogue verification against [the source manifest](sources.csv). All 24 public CSV and JSON files matched after normalizing line endings. The regenerated figure matched the manuscript figure byte for byte. Across the 428 biological recordings, the event, prediction and audit tables matched after decompression. The six arrays in the local flight file also matched.

### OpenSky coverage

The [hourly state sample](https://opensky-network.org/datasets/states/2022-06-27/) returned HTTP 404 for every original object. No local backup passed an original hourly digest. A separate recovery check decoded 1,043,722 records in complete compressed blocks at just 126 distinct timestamps. Of these records, 1,031,000 fell in the 18:00 UTC hour. The 12,428 records from the 08:00 hour required an inferred container header. Block lengths, record counts and timestamps could be checked, but these checks cannot establish whole-file integrity or representative coverage. No state fragments entered a figure, route count, trajectory estimate or spreading simulation.

The [separate PRC validation](proximity/README.md#reproduction-and-validation) uses three additional inputs and checks 45 comparisons. It directly enumerates all simultaneous primary pairs as a check on spatial indexing. Its outputs are separate from the 24 files above.

## Checks

Run `python test_trajectory.py` for ten deterministic checks covering threshold chatter, censoring, persistence, directional entry, missing frames during subsampling, confirmation delay, the sharp bound, partial windows, direction and simultaneous events. These include rejection tests for malformed flight times, invalid endpoints, missing outputs and altered estimates. The three-node deterministic cascade uses numerical tolerance for the library's floating-point two-hop recursion.

Run `python verify.py` to invert the published survival curves. Second differences multiplied by volume must recover an integer multiplicity histogram. The program checks the implied counts, total response, efficiency, maximizing capacity, recorded fold separation, held-out losses, flight volumes and bound classifications. It reconstructs the native-versus-permutation and between-clock rank gaps from the complete spreading tails.

With `--work` the program additionally checks the bounds, non-overlap and duration of biological bouts and recounts every rank in complete pair-windows. A recording with zero detected onsets is retained. It independently counts directed routes from both flight times and the rounded clock at all three bin widths, then checks the regenerated result set against the published tables. Floating-point comparisons allow relative tolerance 1e-10 and absolute tolerance 1e-12 in the table comparison.

The scripts never compare raw counts as if they came from different independent networks. The nested observations range from repeated windows in one flight day to multiple subjects within one recording. No physical coupling, force inference, controlled intervention or out-of-family prediction is claimed.
