# Temporal Network Curvature

[Supplementary Data 1 and reproduction](supplementary_data_1/) · [Consolidated results](data/atlas_consolidated/) · [Data expansion](experiments/atlas_expansion/) · [OpenSky under the Atlas protocol](experiments/trajectory_robustness/AIRPORT_ATLAS.md)

[Coverage audit and horizon recovery](data/atlas_coverage/) · [Reproducible analysis](experiments/atlas_coverage/)

[Trajectory reconstruction supplement](experiments/trajectory_robustness/) · [Encounter definitions and findings](experiments/trajectory_robustness/FINDINGS.md)

[Field experiments and results](docs/field-experiments.md) · [Wide-area GossipSub data and reproducibility guide](experiments/distributed_gossipsub/wan_2026/)

[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25033849.svg)](https://doi.org/10.5281/zenodo.25033849)
[![Lean 4](https://img.shields.io/badge/Lean%204-Formalized-7c3aed.svg)](https://github.com/AI-MathPhys/temporal-network-curvature/tree/main/lean)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/LICENSE)
[![Python 3.10+](https://img.shields.io/badge/python-3.10%2B-blue.svg)](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/pyproject.toml)
[![Manuscript](https://img.shields.io/badge/Manuscript-PDF-1B365D.svg)](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/manuscript/Temporal_Network_Curvature_manuscript.pdf)

Interactions in biological, social, neural, and technological networks unfold in uneven bursts rather than at steady rates. Yet decades of timing-centred measurements—such as burstiness and waiting-time distributions—cannot explain when concentrating contacts in time suppresses collective spreading versus when it accelerates it.

**Temporal Network Curvature (`temporal_curvature`)** is a Python library, Lean 4 formalization, and reproducible research suite establishing a unifying geometric answer: spreading efficiency is governed by **response curvature**. Whenever repeated contacts with the same partner exhibit diminishing returns (concave single-hit contagion), concentrating interactions reduces reach; whenever activation requires reinforcement (convex multi-hit thresholds), concentration amplifies spreading. Alongside the mathematical framework and cross-domain **Temporal Network Atlas** (5.82 billion nonredundant elapsed-time events), this repository provides exact graph-level reachability operators, certified spreading bounds, biological and epidemiological validations, live Go communication testbeds, and machine-checked Lean 4 proofs.

<p align="center">
  <img src="figures/fig1_temporal_atlas.png" width="94%" alt="Structural and timing summaries for the consolidated Temporal Network Atlas"/>
</p>

*The image shows the original figure design. The [updated Atlas](data/atlas_consolidated/) characterizes 387 networks in 174 families across ten domains. The [primary spreading comparison](data/atlas_expansion/expanded_primary.csv) includes 354 networks from 154 families. The earlier manuscript and atlas381 suite preserve the original analyses.*

> **Accompanying Paper & Archival Data**  
> **A curvature principle governs spreading in temporal networks** — Aurélien Pélissier (2026)  
> [Manuscript PDF](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/manuscript/Temporal_Network_Curvature_manuscript.pdf) · [Temporal Network Atlas (Zenodo `10.5281/zenodo.25033849`)](https://doi.org/10.5281/zenodo.25033849) · [Reproducibility Guide](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/docs/REPRODUCIBILITY.md) · [Data Licenses](https://github.com/AI-MathPhys/temporal-network-curvature/blob/main/docs/DATA_LICENSES.md)

---

## What This Repository Provides

- **Curvature Principle & Multiplicity Ordering (`src/temporal_curvature/multiplicity.py`):** Exact discrete summation-by-parts decomposition separating pooled interaction concentration (`L_X - L_Y`) from dynamical response curvature (`Δ²Ψ`), establishing first-order stochastic dominance on pooled interaction ranks as necessary and sufficient for universal concave ordering.
- **Exact Two-Hop Reachability & Certified Bounds (`src/temporal_curvature/twohop.py`, `src/temporal_curvature/strict_time.py`):** Numba-accelerated streaming kernels for graph-exact two-hop reachability (including cycles), strict-time constant-timestamp-batch causality (zero tie-chaining, zero hyperedge cardinality truncation), homogeneous and heterogeneous directed link-probability ($p_e$) Boole-monotone certified upper and lower bounds (plus the zero-parameter Certified Sandwich Midpoint and Clopper–Pearson confidence-box policy certification), Temporal Dynamic Message Passing, and separated pairwise-clique vs. non-pairwise higher-order group-event cascade simulators.
- **Lean 4 Formalization (`lean/`):** Self-contained Lean 4 / Mathlib library mechanically verifying all manuscript theorems and supplementary derivations, layered into reusable finite-calculus foundations (`lean/Curvature/MathlibExt/`) and paper modules (`lean/Curvature/`).
- **Temporal Network Atlas & Cross-Domain Validation (`experiments/theory_benchmarks/`, `scripts/atlas_toolkit/`):** Reproducible 481-system Atlas structural geometry (fuzzy-graph Leiden consensus and out-of-sample dynamical prediction), robustness across five constrained reference models including activity-preserving partner redistribution, independent biological validations in ant-colony pathogen transfer (Stroeymeyt *et al.*) and wild-songbird information diffusion (Firth *et al.*), wearable-sensor epidemiology, coarse-graining contraction, and a standalone Atlas analysis toolkit.
- **Live Communication Testbeds & Public Streams (`experiments/live_testnet/`, `experiments/prospective_wild/`):** Controlled 64-node UDP loopback and 32–128 host unmodified `go-libp2p` GossipSub v1.1 capacity-sweep testbeds (including phase-controlled matched clocks and isolated Linux network-namespace `tc netem` emulation), plus protocol-anchored prospective public stream captures (Ethereum, Polygon, Base, BGP, Bluesky, Wikimedia).
- **Physical & Distributed Hardware Programmes (`experiments/physical_wireless/`, `experiments/physical_robotarium/`, `experiments/distributed_gossipsub/`):** Live physical FIT IoT-LAB Grenoble M3 IEEE 802.15.4 experiments (RIOT OS 2022.07 firmware, 12 hardware reservations across 229 physical M3 boards, 582 live runs spanning phase control, quiet corridors, co-channel burst interference, live 2-hop and 4-hop multi-hop forwarding across a 62 m corridor with 32 protocol + 8 jammer boards in `EXP_ID=463692`, real OML power traces, and 11 SHA-256 frozen prediction locks), 360+196 full-physics Georgia Tech Robotarium simulator trials (CVXOPT barrier certificates + threshold-free SNR calibration), and 334 multi-site/emulated `go-libp2p` GossipSub v1.1 runs with heterogeneous-capacity and curvature-guided adaptive phase control.

---

## Installation & Quickstart

Requires **Python 3.10+** (and **Go 1.22+** only for the live UDP / `go-libp2p` testbeds):

```bash
git clone https://github.com/AI-MathPhys/temporal-network-curvature.git
cd temporal-network-curvature
python -m venv .venv && source .venv/bin/activate
pip install -e ".[all]"

# Fast (<1 s) numerical self-check of the curvature identity & exact two-hop kernel
tnc-info --check
```

```python
import numpy as np
from temporal_curvature import (
    abel_efficiency_difference,
    exact_twohop_with_certified_ub,
    local_efficiency_per_contact,
    threshold_response,
)

# 1. Six-contact schematic (p = 0.5): dispersed (6x1) vs. concentrated (2x3)
c_disp = np.ones(6, dtype=np.int64)
c_conc = np.array([3, 3], dtype=np.int64)
psi1, psi2 = threshold_response(r=1, p=0.5, c_max=8), threshold_response(r=2, p=0.5, c_max=8)

print("1-hit activations:", local_efficiency_per_contact(c_disp, psi1) * 6, "->", local_efficiency_per_contact(c_conc, psi1) * 6)
print("2-hit activations:", local_efficiency_per_contact(c_disp, psi2) * 6, "->", local_efficiency_per_contact(c_conc, psi2) * 6)
print("Exact Abel delta :", abel_efficiency_difference(c_conc, c_disp, psi1))

# 2. Graph-exact two-hop reachability & certified sandwich bound
seg_t = np.array([1.0, 2.0, 3.0], dtype=np.float64)
seg_ptr = np.array([0, 2, 4, 6], dtype=np.int64)
seg_flat = np.array([0, 1, 1, 2, 1, 2], dtype=np.int64)
n2, n_ub, _, _ = exact_twohop_with_certified_ub(seg_t, seg_ptr, seg_flat, 3, 10.0, 0, 0.5)
print(f"Certified sandwich: {n2:.4f} <= E[N] <= {n_ub:.4f}")
```

---

## Reproducing the Paper

See [`docs/REPRODUCIBILITY.md`](docs/REPRODUCIBILITY.md) for the full claim-by-claim mapping, and [`docs/DATA_LICENSES.md`](docs/DATA_LICENSES.md), [`docs/ANONYMIZATION_POLICY.md`](docs/ANONYMIZATION_POLICY.md), and [`docs/DATA_ACCESS_AND_RECONSTRUCTION.md`](docs/DATA_ACCESS_AND_RECONSTRUCTION.md) for data governance and upstream access.

```bash
# 1. Instant verification & unit tests (no external downloads required, <15 s)
python -m experiments.run_suite --group verify
pytest -q

# 2. Verify all manuscript theorems in Lean 4
cd lean && lake exe cache get && lake build --wfail && lake env lean Audit/CurvatureAxiomAudit.lean

# 3. Download Temporal Network Atlas event shards from Zenodo (10.5281/zenodo.25033849)
python -m experiments.fetch_data --list
python -m experiments.fetch_data --zenodo-record 25033850 --only-permissive --skip-lanl --accept-licenses

# 4. Run full experimental groups (install ".[geometry]" for Atlas UMAP/Leiden reconstruction)
python -m experiments.run_suite --list
python -m experiments.run_suite --group geometry  # Atlas geometry, stability & OOS dynamics
python -m experiments.run_suite --group theory    # Multiplicity spectra, exact 2-hop/DMP, D*, RG
python -m experiments.run_suite --group biology   # Ant qPCR holdouts & SocioPatterns epidemiology
python -m experiments.run_suite --group live        # Go UDP loopback & go-libp2p GossipSub testbeds
python -m experiments.run_suite --group validation  # Alternative references, wild songbirds & GossipSub capacity
python -m experiments.run_suite --group atlas_wide  # Atlas-wide group propensity (501 fam.) & 17-descriptor stability (411 fam.)
python -m experiments.run_suite --group reconcile        # Definitive Atlas reconciliation (Stages 1-3, deg-k harmonization & Neuropixels)
python -m experiments.run_suite --group final_validation # Final 9-task Atlas consolidation, hierarchical sensitivity, clocks, matched UMAP & Neuropixels max-t audit
python -m experiments.run_suite --group atlas381         # Full 381-network Atlas dynamical programme (strict-time spreading, 8-horizon crossovers, residuals, validity regime & 5-family robustness)
python -m experiments.run_suite --group fig45_programme  # Figures 4 & 5 strengthening programme (Exps 1-9 + Sec. 3: bio response learning, trophallaxis, great tits, 6-tier IBL surrogates, V1 optogenetics, hetero-p_e certified control, UDP/Robotarium reversal boundaries & adaptive GossipSub)
```

---

## Repository Layout

```text
temporal-network-curvature/
├── src/temporal_curvature/   # Numba-accelerated library, anonymizer & tnc-info CLI
├── lean/                     # Self-contained Lean 4 / Mathlib formalization
├── experiments/              # Unified runner, Zenodo fetcher, benchmarks & Go testbeds
├── scripts/                  # Standalone Atlas toolkit & figure-generation scripts
├── configs/                  # Frozen Atlas geometry & validation protocol configurations
├── data/                     # Derived Tier-1 source tables & Atlas geometry exports
├── figures/                  # All 5 main & 23 supplementary vector PDFs (+ Figure 1 PNG)
├── manuscript/               # Compiled manuscript & Supplementary Information PDF
├── docs/                     # Reproducibility guide, data licenses & anonymization policy
└── tests/                    # Automated pytest suite
```

---

## Citation & License

Code is released under the [MIT License](LICENSE); derived data governance is documented in [`docs/DATA_LICENSES.md`](docs/DATA_LICENSES.md). Machine-readable metadata is in [`CITATION.cff`](CITATION.cff).

```bibtex
@article{pelissier2026curvature,
  author  = {P{\'e}lissier, Aur{\'e}lien},
  title   = {A curvature principle governs spreading in temporal networks},
  year    = {2026},
  url     = {https://github.com/AI-MathPhys/temporal-network-curvature}
}

@dataset{pelissier2026atlas,
  author    = {P{\'e}lissier, Aur{\'e}lien},
  title     = {Temporal Network Atlas: Harmonized Cross-Domain Derived Metrics and License-Audited Anonymized Event Shards},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25033849},
  url       = {https://doi.org/10.5281/zenodo.25033849}
}
```
