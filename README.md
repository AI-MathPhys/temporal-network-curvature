# Temporal Network Curvature

[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/LICENSE)
[![Data License: Multi-license](https://img.shields.io/badge/Derived%20Data-CC%20BY%204.0-blue.svg)](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/DATA_LICENSES.md)
[![Temporal Network Atlas v1.0](https://zenodo.org/badge/DOI/10.5281/zenodo.25033850.svg)](https://doi.org/10.5281/zenodo.25033850)
[![Python 3.10+](https://img.shields.io/badge/python-3.10%2B-blue.svg)](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/pyproject.toml)
[![Lean 4.30.0](https://img.shields.io/badge/Lean%204-Curvature%20%2B%20Renewal%20(0%20sorry)-7c3aed.svg)](https://github.com/AI-MathPhys/temporal-network-curvature/tree/main/lean)
[![Manuscript](https://img.shields.io/badge/Manuscript-PDF%20(61%20pp.)-red.svg)](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/manuscript/Temporal_Network_Curvature_manuscript.pdf)

Interactions in biological, social, and technological networks occur unevenly in time, yet no single timing statistic explains when temporal clustering accelerates or suppresses collective spreading. This repository provides the complete mathematical library (`temporal_curvature`), Lean 4 formalization (`lean/`), live communication testbeds (Go UDP & unmodified `go-libp2p` GossipSub v1.1), protocol-anchored public stream capture pipelines, and end-to-end experiment reproducibility suite accompanying:

> **A curvature principle governs spreading in temporal networks** — Aurélien Pélissier (2026)  
> [Temporal Network Atlas v1.0 (Zenodo `10.5281/zenodo.25033850`)](https://doi.org/10.5281/zenodo.25033850) · [Manuscript &amp; Supplementary PDF (61 pp.)](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/manuscript/Temporal_Network_Curvature_manuscript.pdf) · [Reproducibility Map](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/REPRODUCIBILITY.md) · [Dataset Licenses &amp; Zenodo Policy](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/DATA_LICENSES.md) · [Anonymization Policy](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/ANONYMIZATION_POLICY.md) · [Restricted Data Access Guide](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/DATA_ACCESS_AND_RECONSTRUCTION.md)

<p align="center">
  <img src="https://raw.githubusercontent.com/AI-MathPhys/temporal-network-curvature/main/figures/fig1_temporal_atlas.png" width="92%" alt="Figure 1: Diversity and organization across the Temporal Network Atlas"/>
</p>

*Figure 1 — The Temporal Network Atlas spans 7.4 billion timestamped events across 477 deduplicated source families and 12 domains (**a**), displaying heterogeneous clocks and group propensities (**b,c**) alongside cross-domain structural organization (**d**) that motivates shifting from timing-centred descriptions to response curvature (**e**).*

<p align="center">
  <img src="https://raw.githubusercontent.com/AI-MathPhys/temporal-network-curvature/main/figures/fig2_curvature_principle.png" width="92%" alt="Figure 2: A curvature principle governs the efficiency of repeated interactions"/>
</p>

*Figure 2 — Exact summation-by-parts decomposition separating interaction concentration (`L_X - L_Y`) from dynamical response curvature (`Δ²Ψ`), necessary-and-sufficient first-order stochastic dominance on pooled interaction ranks (`~71%` empirical dominance across the Atlas), threshold phase transitions (`r = 1..4`), and full-cascade single-hit vs. two-hit reversals. All 5 main figures and 9 supplementary figures are in [`figures/`](https://github.com/AI-MathPhys/temporal-network-curvature/tree/main/figures).*

---

## Key Scientific &amp; Algorithmic Components

- **Rank-Tail Spectrum &amp; Multiplicity Ordering (`temporal_curvature.multiplicity`):** Exact discrete summation-by-parts identity
  `e_Ψ^X − e_Ψ^Y = ∑_{m≥1} [L_X(m; D) − L_Y(m; D)] Δ²Ψ(m − 1)`, where `L_X(m; D) = P(R_X > m)` is the rank-tail spectrum of pooled partner-tie encounters, establishing first-order stochastic dominance as necessary and sufficient for process-independent concave ordering, plus arbitrary *r*-hit Binomial threshold curvature `Ψ_r(c; p)` and joint window-and-shuffle studentized sup-*t* simultaneous confidence bands.
- **Graph-Exact Two-Hop Reachability &amp; Certified Bounds (`temporal_curvature.twohop`):** Numba-accelerated O(incidences) streaming kernels with open-addressed L1-cache hash tables implementing:
  - First-exposure-time conditioned two-hop reachability (exact on every fixed pairwise temporal graph, including cycles);
  - Boole-monotone certified sandwich `N_2 ≤ E[N_SI] ≤ N_UB` certifying spreading direction on `58/58` certified atlas &amp; perturbation tasks (`0/482` violations);
  - Finite-*N* Poisson-branching closure, event-driven Temporal Dynamic Message Passing (Koher *et al.*, PRX 2019), and single-hit / same-partner / distinct-partner *r*-hit Monte Carlo simulators.
- **Independent Biological, Epidemiological &amp; Neural Validation (`experiments/theory_benchmarks/`):**
  - Reanalysis of Stroeymeyt *et al.* (2018, *Science*, Zenodo `1480665`): `22` ant colonies, `2,061` untreated workers with laboratory qPCR fungal loads (`r = 0.801` discrete / `0.831` duration saturation vs. `0.267` linear seed contacts; bidirectional out-of-sample cohort holdouts `r = 0.918 / 0.782`, positive `R²_OOS` only for saturation classes).
  - Wearable-sensor epidemiological contact-matrix saturation &amp; sensitivity sweeps across 6 SocioPatterns deployments.
  - Observation coarse-graining contraction (`temporal_curvature.coarsening`), microscopic Weibull scaling (`β_eff = 0.659` vs. empirical `0.648`), and 21 IBL Neuropixels single-unit ISI surrogate controls.
- **Controlled Live Communication Testbeds (`experiments/live_testnet/`, `experiments/prospective_wild/libp2p_gossipsub/`):**
  - 64-process local UDP loopback network (`102` sessions, `4.82M` datagrams): `24/25` grid sign agreement and P4 opposite-sign steering (`+41%` packet rate → single-hit gossip `−0.122`, two-hit quorum `+0.380`).
  - Unmodified `go-libp2p v0.41.1` GossipSub v1.1 on 32 local TCP/Noise hosts (`21` runs, `688,186` wire RPCs): matched-volume interval regularization cuts validator drops `10.32% → 0.30%` (`34×`), latency `10.15 → 1.22 ms` (`8.3×`), and increases 20-ms reach `+69%`.
- **Protocol-Anchored Prospective Public Streams (`experiments/prospective_wild/`):** 24-hour capture (`31.3M` events across Ethereum, Polygon, Base, RIPE RIS BGP, Bluesky Jetstream, Wikimedia SSE), five-date replication (`35` windows), and competing strictly causal next-hour forecasting baselines (persistence, expanding token means, linear volume, distinct partners).
- **Reproducible Temporal Network Atlas Geometry (`experiments/theory_benchmarks/exp_atlas_*.py`, `configs/atlas_geometry.json`):** Full descriptor audit and missingness reconciliation (`data/atlas_structural_descriptors.csv`, `data/atlas_descriptor_audit.csv`, 116-shard coarsening/thinning/truncation benchmark `data/atlas_invariance_116_extended.csv`), three structural representations (`A_original`, log-transformed `B_transformed`, spline/linear size-adjusted `C_size_*`), UMAP fuzzy-simplicial-set Leiden consensus clustering (`k ∈ {20, 30, 40}`, `γ ∈ {0.8, 1.0, 1.2}`, 20 seeds, `K = 4..12`) with 200 full-refit 80%-subsample stability evaluations (peaking at `K = 9` regions with `ARI = 0.857 ± 0.075`, mean region Jaccard `0.858`, UMAP silhouette `0.506` vs. `0.250` for legacy Ward), strict 10×5-fold OOS and leave-one-domain-out dynamical prediction benchmarks, and 8-panel diagnostic figure [`figures/atlas_geometry_diagnostics.pdf`](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/figures/atlas_geometry_diagnostics.pdf).
- **Standalone Temporal Network Atlas Toolkit (`scripts/atlas_toolkit/`, also packaged as `atlas_v1_toolkit.zip` on [Zenodo `10.5281/zenodo.25033850`](https://doi.org/10.5281/zenodo.25033850)):** Self-contained CLI scripts to unpack the Atlas (`download_and_unpack.py`), extract all 8 timing + 9 structural network properties &amp; 5-family AIC waiting-time fits (`compute_atlas_features.py`), run binning/thinning stability benchmarks (`compute_coarse_graining.py`), generate the 481-system UMAP manifold and project custom `.npz` shards (`generate_atlas_umap.py`), and compute zero-parameter curvature-principle spreading, certified bounds, DMP, and crossover $D^*$ predictions (`predict_spreading.py`).
- **Complete Lean 4.30.0 / Mathlib Formalization (`lean/`):**
  - **`Curvature` (`lean/Curvature.lean` + 7 submodules under `lean/Curvature/`, `3,732` lines, `175` declarations, `0 sorry`, `0` warnings under `--wfail`):** Mechanically verifies **all 10 formal manuscript statements** (marginal-response lemma, finite &amp; countably infinite summation-by-parts multiplicity-spectrum theorem &amp; oscillatory counterexample, necessary-and-sufficient first-order stochastic dominance ordering &amp; crossing-spectra corollary, general *r*-hit Binomial curvature &amp; 6-contact reversal, exact first-exposure-time conditioned two-hop reachability on arbitrary cyclic graphs &amp; 3-node counterexample, branching–saturation decomposition, Boole-monotone certified multi-hop sandwich &amp; spreading-reversal theorem, measure-theoretic nested-filtration log-hazard contraction with strictness, heterogeneous Poisson counterexample &amp; cavity-survival variance bound) plus **all 4 Supplementary Part G derivations** (compensated multi-pool shared-wave sign reversal, XOR Markov flip &amp; zero-pair-correlation collective-tail counterexamples, Reid–Williamson Bayes-entropy integral, and Bernstein-ellipse excursion bound). See [`lean/CURVATURE_FORMALIZATION.md`](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/lean/CURVATURE_FORMALIZATION.md) and `lean/Audit/CurvatureAxiomAudit.lean` (`47/47` audited theorems depend strictly on `[propext, Classical.choice, Quot.sound]`).
  - **`Renewal` (`lean/Renewal/`, `157` modules):** Companion formalization of hazard-preserving renewal dynamics, static balancing, thinning semigroups, and cavity-survival foundations (`lean/FORMALIZATION_STATUS.md`). *(Lean proofs live in this GitHub repository; the Zenodo Atlas release focuses strictly on the Temporal Network Atlas data and analysis toolkit.)*

---

## Installation

Requires **Python 3.10+** (and **Go 1.22+** only if re-running the live UDP / `go-libp2p` socket testbeds).

```bash
git clone https://github.com/AI-MathPhys/temporal-network-curvature.git
cd temporal-network-curvature
python -m venv .venv && source .venv/bin/activate
python -m pip install -e ".[all]"

# Fast (<1 s) numerical self-check of the curvature identity & exact two-hop counterexample
tnc-info --check
```

---

## Quickstart (`temporal_curvature`)

```python
import numpy as np
from temporal_curvature import (
    abel_efficiency_difference,
    exact_twohop_operator,
    exact_twohop_with_certified_ub,
    local_efficiency_per_contact,
    rank_tail_spectrum,
    threshold_response,
)

# 1. Six-contact schematic (p = 0.5): dispersed (6x1) vs concentrated (2x3)
c_disp = np.ones(6, dtype=np.int64)
c_conc = np.array([3, 3], dtype=np.int64)
psi1 = threshold_response(r=1, p=0.5, c_max=8)
psi2 = threshold_response(r=2, p=0.5, c_max=8)

print("1-hit expected activations:", local_efficiency_per_contact(c_disp, psi1) * 6, "->", local_efficiency_per_contact(c_conc, psi1) * 6)
print("2-hit expected activations:", local_efficiency_per_contact(c_disp, psi2) * 6, "->", local_efficiency_per_contact(c_conc, psi2) * 6)
print("Exact Abel identity delta :", abel_efficiency_difference(c_conc, c_disp, psi1))
print("Rank-tail L_conc(m=1..3)  :", rank_tail_spectrum(c_conc, m_max=3))

# 2. Graph-exact two-hop reachability & Boole-monotone certified sandwich (p = 0.5)
seg_t = np.array([1.0, 2.0, 3.0], dtype=np.float64)
seg_ptr = np.array([0, 2, 4, 6], dtype=np.int64)
seg_flat = np.array([0, 1, 1, 2, 1, 2], dtype=np.int64)
_, g1, _, g2_exact, _ = exact_twohop_operator(seg_t, seg_ptr, seg_flat, 3, 10.0, 0, 0.5)
n2, n_ub, _, _ = exact_twohop_with_certified_ub(seg_t, seg_ptr, seg_flat, 3, 10.0, 0, 0.5)
print(f"Exact two-hop T_12={g2_exact:.6f} (vs flawed sweep 0.4375); Certified sandwich: {n2:.4f} <= E[N] <= {n_ub:.4f}")
```

---

## Reproducing Paper Results

See **[`REPRODUCIBILITY.md`](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/REPRODUCIBILITY.md)** for the full claim-by-claim, figure-by-figure, and table-by-table mapping.

### Step 1 — Instant Verification &amp; Unit Tests (No External Downloads Required, `<10 s`)

```bash
# Reproduce the 3 core findings from primitive/raw inputs + run 46-check SHA-256 audit
python -m experiments.run_suite --group verify

# Run the complete pytest test suite (math identities, anonymizer, license gate, geometry, Lean integrity)
pytest -q
```

### Step 1b — Reconstruct the Temporal Network Atlas Structural Geometry (No Raw Event Downloads Required)

```bash
python -m pip install -r requirements-atlas-geometry.txt
python experiments/theory_benchmarks/exp_atlas_geometry.py
python experiments/theory_benchmarks/exp_atlas_geometry_stability.py
python experiments/theory_benchmarks/exp_atlas_region_dynamics.py
# Or run all three stages via the unified runner:
python -m experiments.run_suite --group geometry
```

### Step 1c — Verify All Manuscript Theorems in Lean 4.30.0

```bash
cd lean
lake exe cache get
lake build Curvature --wfail
lake env lean Audit/CurvatureAxiomAudit.lean
```

### Step 2 — Temporal Network Atlas v1.0 (Zenodo [`10.5281/zenodo.25033850`](https://doi.org/10.5281/zenodo.25033850)) &amp; License Inspection

Raw third-party event streams are **not** bundled inside this MIT repository. All **1,537** catalogued records (`477` source families) are published on Zenodo as **Temporal Network Atlas v1.0** ([`https://zenodo.org/records/25033850`](https://zenodo.org/records/25033850); Version DOI [`10.5281/zenodo.25033850`](https://doi.org/10.5281/zenodo.25033850), Concept DOI [`10.5281/zenodo.25033849`](https://doi.org/10.5281/zenodo.25033849)) under a strict, license-audited three-tier model (see **[`DATA_LICENSES.md`](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/DATA_LICENSES.md)**, **[`ANONYMIZATION_POLICY.md`](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/ANONYMIZATION_POLICY.md)**, and **[`DATA_ACCESS_AND_RECONSTRUCTION.md`](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/DATA_ACCESS_AND_RECONSTRUCTION.md)**):

- **Tier 1 (CC BY 4.0 — 100% coverage, all 1,537 records):** Sanitized master catalogue (`atlas_v1_catalogue_public.csv`), 109 coarse-grained structural &amp; timing descriptors (`1,381` records), and all derived benchmark tables (`data/`).
- **Tier 2 (License-segregated ZIP bundles — `136` explicitly cleared, zero-PII anonymized CSR `.npz` shards):** Separate bundles for `CC0-1.0/PDDL/USGov-PD` (`57` shards), optional `CC0-1.0` LANL Cyber1 (`1` shard, `4.7 GB`), `CC-BY-4.0` (`53` shards), `CC-BY-SA-4.0` (`1` shard), `ODbL-1.0` (`10` shards), and clearly segregated Non-Commercial `CC-BY-NC-SA-3.0` SocioPatterns (`14` shards), each shipping `LICENSE.txt`, `ATTRIBUTION.md`, and `MANIFEST.json`.
- **Tier 3 (`atlas_v1_restricted_datasets_manifest.json` — `1,401` records):** Complete provenance and step-by-step upstream retrieval recipes for credentialed (PhysioNet MIMIC-IV/eICU/INSPIRE), mixed-aggregator (KONECT, Network Repository, SNAP, TGB, Cornell), API-gated (Global Fishing Watch, CRAWDAD), and unspecified-license archives.

```bash
# Inspect all tiers, verified licenses, and excluded datasets
python -m experiments.fetch_data --list
python -m experiments.fetch_data --restricted-summary

# Download commercially permissive Atlas bundles directly from Zenodo (skip optional 4.7 GB LANL Cyber1 with --skip-lanl)
python -m experiments.fetch_data --zenodo-record 25033850 --only-permissive --skip-lanl --accept-licenses

# Point experiment scripts to your extracted Atlas cache
eval "$(python -m experiments.fetch_data --env)"
```

### Step 3 — Run Full Experimental Suites &amp; Live Communication Testbeds

```bash
python -m experiments.run_suite --list
python -m experiments.run_suite --group geometry  # Reconstruct 481-system Atlas graph consensus, 200-subsample stability & OOS/LODO dynamics
python -m experiments.run_suite --group theory    # Multiplicity spectra, exact 2-hop/DMP, certified bounds, D*, Weibull RG, audits
python -m experiments.run_suite --group biology   # Stroeymeyt 2018 ant qPCR holdouts + SocioPatterns epidemiology sweeps
python -m experiments.run_suite --group live      # 64-node local UDP loopback + 32-host unmodified go-libp2p GossipSub v1.1 (requires Go)
python -m experiments.run_suite --group wild      # Protocol-anchored public EVM/BGP/Bluesky/Wikimedia capture
python -m experiments.run_suite --group figures   # Regenerate vector figures into output/figures/
```

---

## Repository Structure

```text
temporal-network-curvature/
├── src/temporal_curvature/      # Installable Numba-accelerated library + shard anonymizer + tnc-info CLI
├── configs/                     # Frozen JSON configuration for Atlas geometry reconstruction
├── experiments/
│   ├── run_suite.py             # Unified experiment runner (--list, --group, --script)
│   ├── fetch_data.py            # License-audited data inspector & Zenodo fetcher
│   ├── theory_benchmarks/       # 14 theorem, atlas geometry, biology, epidemiology, RG & audit scripts
│   ├── live_testnet/            # 64-process Go UDP loopback harness & steering runner
│   └── prospective_wild/        # Unmodified go-libp2p GossipSub v1.1 + public stream capture
├── scripts/                     # Figure regeneration & Zenodo Atlas v1.0 anonymization/packaging scripts
├── lean/                        # Lean 4.30.0 / Mathlib formalization: Curvature (all paper theorems) + Renewal
├── data/                        # Derived Tier-1 source tables, Atlas geometry exports, manifest & SHA-256 audit
├── figures/                     # Publication vector PDFs (5 main + 9 SI) + Atlas geometry diagnostics PDF
├── manuscript/                  # Compiled manuscript + Supplementary Information PDF
└── tests/                       # Automated pytest suite (math, anonymization, licenses, geometry, Lean)
```

---

## Citation

```bibtex
@article{pelissier2026curvature,
  author  = {P{\'e}lissier, Aur{\'e}lien},
  title   = {A curvature principle governs spreading in temporal networks},
  year    = {2026},
  url     = {https://github.com/AI-MathPhys/temporal-network-curvature}
}

@dataset{pelissier2026atlas,
  author    = {P{\'e}lissier, Aur{\'e}lien},
  title     = {Temporal Network Atlas v1.0: Harmonized Cross-Domain Derived Metrics and License-Audited Anonymized Event Shards},
  year      = {2026},
  publisher = {Zenodo},
  version   = {1.0.0},
  doi       = {10.5281/zenodo.25033850},
  url       = {https://doi.org/10.5281/zenodo.25033850}
}
```
