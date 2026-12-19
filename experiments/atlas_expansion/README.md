# Reproducing the Atlas extension

Read the [scientific report](../../data/atlas_expansion/README.md) and [validation notes](../../data/atlas_expansion/VALIDATION.md) first. The repository supplies the code and results. Rebuilding from source requires access to the underlying archives and historical shards. The six time-indexed NPZ files, private Parquet partitions, service keys and detector recordings must remain in private scratch space.

## Environment and layout

The run used Windows, PowerShell 7 with .NET, Python 3.12.10, 16 logical processors and 64 GiB installed RAM. Reserve several hundred GB of local disk beyond the input archives for materialized arrays, temporary joins and parent lookups. Run the stages sequentially and bound BLAS threads. Two workers are a starting point. See [runtime](../../data/atlas_expansion/runtime.csv) for recorded computation times. Accumulated worker times are not elapsed wall time. Process high-water memory is shared across successive operations.

Tested Python packages included numpy 2.5.1, pandas 3.0.5, scipy 1.18.1, pyarrow 25.0.1, duckdb 2.0.1, scikit-learn 1.9.0, numba 0.67.0, h5py 3.16.0, networkx 3.6.1, igraph 1.0.0, leidenalg 0.12.0, umap-learn 0.5.12, matplotlib 3.11.1, statsmodels 0.15.0 and psutil 7.2.2. Install the repository requirements first. Run from the repository root with assertions enabled. Use fresh scratch directories whenever code, input identity or protocol changes. Stages reuse existing partition files and simulation checkpoints.

Set $base to the private Atlas workspace. It contains datasets/temporal_event_atlas/raw, datasets/atlas_consolidation/outputs/atlas_inventory.csv (paths relative to the store, SHA-256 digests) and output/atlas_v1_1/rechecked/overlay.csv (corrected stream IDs, paths and digests). Supply the original NPZ inputs listed in recovery_inputs.csv in $work/inputs. Supply the catalogue from Supplementary Data 1. The companion data and configs directories must include the original Atlas benchmark files.

```powershell
$ErrorActionPreference='Stop'
$PSNativeCommandUseErrorActionPreference=$true
$env:PYTHONPATH="$PWD/src;$PWD/experiments/theory_benchmarks"
$env:OPENBLAS_NUM_THREADS='1'
$env:OMP_NUM_THREADS='1'
$base='../..'
$work='../atlas_compute'
$root="$work/expanded"
$store="$base/datasets/temporal_event_atlas"
$raw="$store/raw"
$code='experiments/atlas_expansion'
$out="$work/rebuilt"
$catalogue='../tn-atlas-latex/supplementary_data_1/complete_catalogue.csv'
New-Item -ItemType Directory -Force -Path $root,$out
python -m pytest tests/test_strict_dense.py tests/test_atlas381_programme.py
python experiments/theory_benchmarks/exp_atlas_recovery.py --atlas-dir "$work/inputs" --work "$work/results" --workers 2 --fast
```

Recovery preserves the original 150,000-event cap, 20 windows, six source draws and reference budget (three primary, two secondary), strict timestamp rule, adaptive simulation and seeds. Limits are 7,200 seconds for primary settings, 3,600 for secondary and one billion pair operations under the guard. Large windows can be cached separately with prefetch.py using the same draws and keys. Concurrent writes require distinct tasks. Dense and sparse paths optimize the scalar-probability recurrences. Empirical parity covers three draws in each of four inputs. It does not prove equivalence under arbitrary heterogeneous probabilities.

## Reconstruct and audit

Match the folder names in ingest.py and quantum.py. Decode the binary inputs in separate PowerShell processes. Rebuild outputs in private storage and retain source order within tied timestamps.

```powershell
python "$code/verify_sources.py" "$base/datasets/atlas_consolidation/outputs/atlas_inventory.csv" $store "$root/hashes.csv"
foreach ($kind in 'google','alibaba','solana') {
    python "$code/ingest.py" --raw $raw --out $root --workers 2 $kind
}
foreach ($kind in 'mawi','nasdaq') {
    pwsh -File "$code/decode.ps1" -Kind $kind -Raw $raw -Out $root
    python "$code/binary_tables.py" $root $kind
}
pwsh -File "$code/mrt.ps1" -Raw $raw -Out $root
foreach ($kind in 'google','alibaba','mawi','nasdaq') {
    python "$code/project.py" $root $kind
}
python "$code/routing.py" $root
python "$code/solana.py" $root
python "$code/quantum.py" $raw "$root/quantum"
python "$code/corrections.py" $base $root
python "$code/checks.py" $root
python "$code/chains.py" $root
python "$code/stream_checks.py" $root
python "$code/spotcheck.py" $raw $root
```

## Characterize, predict and refit

```powershell
python "$code/evaluate.py" $root google nasdaq ripe mawi mawi_flow alibaba mooc school2011 school2012 --steps base,spread,rank,propensity,ladder,robustness,tails
$env:PYTHONHASHSEED='0'
foreach ($mode in 'clock','phase','alt') { python "$code/secondary.py" $root $mode }
python "$code/block_sensitivity.py" $root mawi mawi_flow nasdaq ripe google alibaba
python "$code/combine.py" $work $out --geometry --refit
python "$code/inventory.py" $catalogue $root $out
python "$code/summarize.py" $root $out
python "$code/parity.py" $work $out
python "$code/figures.py" $out
python "$code/validate_release.py" $work $out
```

The external panel fits the historical training specification once on the original 341 observations. Fifteen-neighbour projection assigns new observations to existing regions. Corrections and MAWI flows are dependent views. The independent new-family test has five families. Higher-order recovery is a selected computational subset. Equal family weights and family resampling limit overrepresentation. The exploratory refit rebuilds the structural geometry separately, with a 20-seed consensus over neighbourhoods 12, 18, 25 and 30 and resolutions 0.8, 1 and 1.2. Prediction comparisons include repeated five-fold family splits and held-out domains. The phase protocol uses separate blocks capped at 400,000 events. Larger-block propensity estimates are sensitivity analyses.

The final validator tests exact equality for every previously resolved historical row, recomputes spread and sign identities, cross-checks prediction errors, and compares CSV and Parquet dimensions, columns and numerical values. Runtime, hashes of reserialized files and floating-point last digits may depend on the platform. The original 381-network publication tables stay frozen. The extension does not regenerate every historical manuscript file.
