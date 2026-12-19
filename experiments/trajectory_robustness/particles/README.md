# F6 · Do nearby swimmers align under a shared light signal?

**All three missing archives have been recovered.** [Zenodo record 5025779](https://zenodo.org/records/5025779) preserves the [Dryad release](https://doi.org/10.5061/dryad.bh52d) by Romensky, Scholz and Lobaskin. All six files match the original Atlas SHA-256 values. The three recovered ZIPs total 1,724,890,080 bytes. The [paper](https://pmc.ncbi.nlm.nih.gov/articles/PMC4528574/) and [supplementary methods, pp. 4–5](https://www.ebi.ac.uk/biostudies/files/S-EPMC4528574/rsif20150015supp1.pdf) describe the light field, cell lengths, chamber and imaging. See the [analysis protocol](PROTOCOL.md) for processing choices.

## What is measured

The 29 experimental CSVs include one file of frame summaries, `exp-ftau-0.48-T02-coord.csv`. The rest contain 8,929,601 positions in 613,228 contiguous Imaris Parent tracks. The spot ID is unique within a recording. The number of tracks is not a cell count. File medians range from 7 to 21 frames per track. The two simulation parts contain 62 and 47 field and order-parameter files. Those aggregate variables cannot identify pairs.

Coordinates are exported in µm. Their ranges reach about 1,285 by 1,283 µm in most files, exceeding the nominal 1 mm square field in the methods. We keep the exported scale and vary the radius. The 50 by 5 mm channel has depth 400 µm. Projected overlap need not imply physical contact. Frame intervals range from 100 to 500 ms by field setting. The filenames give normalized frequency, with no reliable conversion to seconds for each recording. No track is wrapped periodically, interpolated or linked across gaps.

## What changed

* **Segmentation.** For a 40 µm approach, 1,046,223 bouts already present at joint entry were excluded. Of 900,732 observed starts, 691,920 had a censored end. In complete 50-frame windows, eliminating the 8 µm exit margin raised repeats from 6,607 of 897,926 onsets to 31,227 of 955,603. This explains the maximum rank-tail difference of 0.02532 (paired file bootstrap 0.02030–0.03026) at rank one. Changing radius from 30 to 50 µm roughly doubled total single-hit yield while efficiency stayed near 0.20.
* **Environment.** Average tracked population per observed frame ranged from 133 to 1,010 by file. The fraction of positions with at least two neighbours within 40 µm ranged from 9% to 80%. Mean frame-level directional order ranged from 0.066 to 0.194. Tracking coverage and crowding both affect these measures.
* **Heading.** The mean increase in pair heading cosine was 0.0646 for observed approaches and 0.0509 for the reflected control. Their difference was 0.0136 (95% paired interval 0.0046–0.0227). Requiring displacements above 4 µm gave 0.0092 (−0.0033 to 0.0200). At the later horizon only 98,901 approaches remained eligible, down from 142,660. The difference for 2,642 repeat approaches at the first horizon was especially uncertain (0.0495, −0.1252 to 0.2187). The control shows how much an approach-conditioned comparison can change under shared forcing. Residuals can also reflect anisotropy, asymmetry, missing tracks and position error.
* **Prediction.** Across 557,998 held-out forecasts, adding local geometry reduced mean squared error by 0.336%. Adding primary encounter history then gained 0.023%. Compared with any recent encounter, count and saturation together gained 0.0068% (−0.0036% to 0.0167%). History aggregates partners and cannot identify a same-pair saturation law. The outcome is later motion measured from the same trajectories. There is no independently measured contact or force. Short identities preclude a persistent-node spreading benchmark.

## Reproduce from the parent directory

Use the [parent environment](../README.md). Set `inputs` to the directory containing `raw` and `work` to a separate output directory. Only aggregate tables are versioned. The recovery command uses the public Zenodo files with the original [manifest](../sources.csv) hashes. No token is needed.

```sh
python recover.py inputs --include particles --jobs 3
python recover.py inputs --check --include particles
python particles/check_archives.py inputs
python particles/analyse.py inputs work --workers 4
python particles/forecast.py work
python particles/verify.py --work work
```

Run `python particles/verify.py` alone for synthetic all-pairs comparisons and algebraic checks of the committed tables. The data run verifies the experimental digest, reads both ZIP levels, uses the shared episode state machine and computes the existing Atlas descriptors. Constant inter-event gaps can give undefined correlations and the two-sample KS implementation can fall back to its asymptotic calculation. These diagnostics do not enter the forecasts.

Local files named `*_0.csv.gz` and `*_1.csv.gz` contain the observed and reflected bouts, respectively. Indices are zero-based. The exclusive stop is the start of sustained separation or the observation boundary. Left and right flags indicate censoring. The `a` and `b` indices refer to the corresponding file's `*_parents.npy` map. Rule IDs follow the insertion order in `RULES`. The complete-exit check filters primary bouts. Its future exit information is excluded from forecasting.

## Output guide

| Tables | Interpretation |
| --- | --- |
| [recordings](results/recordings.csv) and [structure](results/structure.csv) | Source audit and descriptors by recording and rule. Reflected pairs have no global graph. Blank fields mark undefined or inapplicable descriptors. |
| [spectra](results/spectra.csv) and [sensitivity](results/sensitivity.csv) | Complete-window rank tails and comparisons to primary, with 1,000 paired file resamples. Capacity gap is efficiency at the maximizing rank for the alternative minus primary. |
| [alignment](results/alignment.csv) and [contrast](results/contrast.csv) | File means, counts and observed minus reflected changes. Delay starts the later two-frame displacement. Floor and margin are in µm. |
| [losses](results/losses.csv) and [forecast](results/forecast.csv) | Five-fold test losses and fractional reduction in equal-file mean loss. Multiply by 100 for percent. Both motion analyses use 4,000 paired file resamples with fixed predictions or per-file statistics. These are exploratory marginal intervals. |
