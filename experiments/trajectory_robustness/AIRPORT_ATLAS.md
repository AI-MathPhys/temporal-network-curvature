# Airport connectivity under the common Atlas protocol

The external check uses the first reception of 54,155 distinct legs between 6,403 inferred airport codes on 27 June 2022. We fixed this convention before the standard run. Earlier directed analyses already used this day. In accordance with the companion [protocol](PROTOCOL.md), the results remain outside both the 387 structural observations and the five new-family test. The one-day sample shares OpenSky provenance with the selected PRC tracks. The existing OPDI inventory describes separate January, April, July and October 2022 windows. No June observation was added to those counts.

The day spans 50.43 mean positive node gaps. Four of five standard settings were evaluated. The 100-gap condition lacks support. At ten gaps and transmission probability 0.20, log shuffled divided by native simulated reach is +0.0199 (simulation SE 0.1135). The two-hop, interval-midpoint and DMP estimates are +0.2164, +0.0702 and −0.0884. No evaluated direction is certified. [Results](airport/airport_spreading.csv) and [transferred models](airport/external_predictions.csv) use the same strict participant-pair model as the Atlas. The separate [directed analysis](results/flights/spreading.csv) preserves route orientation and uses its own matched sources. Neither protocol estimates physical travel times.

## Reproduction

Use a full checkout, the [Atlas environment](../atlas_expansion/README.md) and the input file listed under flights in sources.csv. Set PYTHONHASHSEED to 0. From the repository root add src, experiments/theory_benchmarks and experiments/atlas_expansion to PYTHONPATH. For example in PowerShell:

```powershell
$env:PYTHONHASHSEED='0'
$env:PYTHONPATH="$PWD/src;$PWD/experiments/theory_benchmarks;$PWD/experiments/atlas_expansion"
python experiments/trajectory_robustness/airport_atlas.py $flightlist $private_scratch $aggregate_output
```

Use new private scratch space for each data revision. Keep the original series, reconstructed legs and cache private. Data from The OpenSky Network, https://www.opensky-network.org, [June 2022 release](https://doi.org/10.5281/zenodo.6797232). Cite this source and provide OpenSky with a link to resulting publications as described in [the source terms](SOURCES.md).
