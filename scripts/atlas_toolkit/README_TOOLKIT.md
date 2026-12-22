# Temporal Network Atlas — Standalone Analysis Toolkit

[Temporal Network Atlas on Zenodo · permanent DOI](https://doi.org/10.5281/zenodo.25033849)

Use these utilities to inspect individual event arrays and compute descriptors or spreading predictions. For the paper’s cohorts, statistical summaries and UMAP, use the [reproduction guide](../../docs/REPRODUCIBILITY.md). The [file-specific terms](../../docs/atlas_v1.3/DATA_LICENSES.md) apply to every download.

## Setup

```bash
pip install -r requirements.txt
```

## 1. Verify Checksums & Unpack the Atlas

```bash
# Verify downloaded Zenodo files against SHA256SUMS.txt
python download_and_unpack.py --zenodo-dir /path/to/zenodo_release --verify

# Unpack Tier 1 (all 1,537 records) + commercially permissive Tier 2 anonymized shards
python download_and_unpack.py --zenodo-dir /path/to/zenodo_release --unpack ./atlas_data --only-permissive

# (Optional, academic non-commercial research only) Also unpack SocioPatterns proximity shards:
python download_and_unpack.py --zenodo-dir /path/to/zenodo_release --unpack ./atlas_data --include-noncommercial

# Look up upstream download & reconstruction recipes for any excluded Tier-3 dataset:
python download_and_unpack.py --zenodo-dir /path/to/zenodo_release --lookup konect:edit-enwiki
```

## 2. Generate Network Properties & Structural/Temporal Features

Computes all 8 resolution-sensitive timing observables (`F1..F8`), all 9 coarse-graining-invariant coordinates (`I1..I9`), basic statistics (`nodes`, `events`, `duration`, `mu`, IET quantiles), and 5-family AIC waiting-time fits (`exponential`, `gamma`, `weibull`, `lognormal`, `pareto`):

```bash
python compute_atlas_features.py --input ./atlas_data/shards --output ./results/my_features.csv --workers 4
```

## 3. Run Coarse-Graining & Thinning Stability Analyses

Subjects any shard(s) to timestamp binning ($\Delta/\mu \in \{0, 0.1, 0.5, 2, 10\}$) and independent Bernoulli thinning ($p \in \{1.0, 0.5, 0.2\}$), reproducing the stability contrast between timing descriptors and broader structural invariants:

```bash
python compute_coarse_graining.py --input ./atlas_data/shards --output-dir ./results/coarsening --workers 4
```

## 4. Structural map

For Figure 1d and Figures S2–S3, use the [387-network display coordinates and projection code](../../data/atlas_consolidated/figure_inputs/fixed_reference/). The [figure inputs](../../data/atlas_consolidated/figure_inputs/) include the separate full refit. Use `network_id` to join records.

## 5. Predict Spreading, Certified Bounds & Crossover Horizons ($D^*$)

Computes rank-tail multiplicity spectra $L_X(m; D)$, dominance regimes, exact two-hop reach $N_2$, branching $\mathcal{B}_{\mathrm{tree}}$ vs. saturation $\mathcal{S}_{\mathrm{cone}}$, Boole-monotone certified sandwich $[N_2, N_{\mathrm{UB}}]$, finite-$N$ closure, Temporal DMP, and 8-horizon crossover $D^*$:

```bash
# Single horizon D = 10*mu at p = 0.20
python predict_spreading.py --input ./atlas_data/shards --output ./results/predictions_10mu.csv --p 0.20 --horizon 10

# Full 8-point horizon ladder D/mu in {1, 2, 5, 10, 20, 50, 100, 200} + crossover D*
python predict_spreading.py --input ./atlas_data/shards/Animals_and_cells/bio-intervention-rock-hyrax.npz \
  --output ./results/hyrax_ladder.csv --horizon-ladder
```

For the full paper reproduction suite (biological ant holdouts, live Go UDP & GossipSub testbeds, prospective public streams), see <https://github.com/AI-MathPhys/temporal-network-curvature>.
