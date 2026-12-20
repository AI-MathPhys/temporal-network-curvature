> **Historical v1.0 document.** For the corrected Atlas, use the [v1.1 guidance](atlas_v1.1/DATA_LICENSES.md), [corrections](atlas_v1.1/CORRECTIONS.md) and [credits](atlas_v1.1/SOURCE_CREDITS.csv). See the [permanent Atlas DOI](https://doi.org/10.5281/zenodo.25033849) for the current release.

# Temporal Network Atlas v1.0 — Dataset Provenance, Licensing & Multi-Tier Release Policy

Accompanying: **Aurélien Pélissier**, *"A curvature principle governs spreading in temporal networks"* (2026).  
Companion Code & Reproducibility Repository: [`AI-MathPhys/temporal-network-curvature`](https://github.com/AI-MathPhys/temporal-network-curvature).  
Published Zenodo Dataset Archive: **Temporal Network Atlas v1.0** — [`https://zenodo.org/records/25033850`](https://zenodo.org/records/25033850) (DOI [`10.5281/zenodo.25033850`](https://doi.org/10.5281/zenodo.25033850); Concept DOI [`10.5281/zenodo.25033849`](https://doi.org/10.5281/zenodo.25033849)).

This document summarizes our upstream license audit (verified directly against official Zenodo, Dryad, Figshare, 4TU, GitHub, GBIF, DataSF, and institutional portals on **2026-12-10**) across all **1,537 catalogued logical records**, **477 deduplicated source families**, and **136 upstream archives**.

> **Core compliance principle:** Raw third-party datasets are **never** bundled inside the MIT-licensed GitHub repository. In the companion Zenodo archive (**Temporal Network Atlas v1.0**), third-party event streams are redistributed **only** when their upstream license was explicitly verified to permit third-party redistribution of anonymized processed derivatives, and are strictly segregated into **license-homogeneous ZIP bundles**, each carrying its own `LICENSE.txt`, `ATTRIBUTION.md`, and `MANIFEST.json`. Datasets with credentialed DUAs, non-redistribution terms, mixed-aggregator upstream rights, or unspecified licenses are **strictly excluded from event redistribution** and are represented solely through openly licensed **coarse-grained derived statistical metrics** (Tier 1) plus pinned upstream retrieval instructions (Tier 3).

---

## Three-Tier Release Architecture

| Tier | Archive / Artifact | Coverage | License | Commercial Use | Contents |
| :--- | :--- | ---: | :--- | :--- | :--- |
| **Tier 1** | `atlas_v1_catalogue_and_derived_metrics.zip` | **1,537 / 1,537** records (477 families) | **CC BY 4.0** | Permitted w/ attribution | Sanitized harmonized catalogue, 109 coarse-grained structural & waiting-time descriptors (`1,381` records), multiplicity spectra, two-hop/DMP/certified bounds, 8-horizon crossovers, 47 perturbation summaries, Stroeymeyt 22-colony/2,061-ant summaries, epidemiological matrices, 21 IBL neural coarsening curves, 102 UDP & 21 GossipSub runs, 24-h & 5-date wild stream summaries |
| **Tier 2a** | `atlas_v1_shards_cc0_public_domain.zip` | **57** anonymized shards | **CC0 1.0 / PDDL 1.0 / USGov-PD** | Permitted without restriction | 43 Dryad biological/engineered/mechanism datasets, 9 NOAA GOES-R lightning networks, USGS GCCEL seismic arrivals, NASA IVS VLBI, DataSF Fire/EMS (PDDL), Zenodo 4744654 pollination (CC0), NUWiNS 5G (CC0) |
| **Tier 2b** | `atlas_v1_shards_cc0_lanl_cyber1.zip` | **1** optional massive shard | **CC0 1.0** | Permitted without restriction | Los Alamos National Laboratory Comprehensive Multi-Source Cyber-Security Events (~4.7 GB; isolated as optional download) |
| **Tier 2c** | `atlas_v1_shards_cc_by_4.zip` | **53** anonymized shards | **CC BY 4.0** | Permitted w/ attribution | 22 Open University OULAD courses, 16 Zenodo 21320892 Paneth-cell organoids, 5 Zenodo OCEL 2.0 logs, Hill of Towie wind farm, WDSEventDB, Heavy Clay LSS, ORBITAAL Bitcoin entities, 4TU 16912522 quantum stack, UCI Online Retail II, UCDP GED, GWOSC GWTC, GBIF NEON ticks, EuPPollNet |
| **Tier 2d** | `atlas_v1_shards_cc_by_sa_4.zip` | **1** anonymized shard | **CC BY-SA 4.0** | Permitted w/ attribution + ShareAlike | Pierre Auger Observatory Open Data cosmic-ray shower hypergraph (Zenodo `10488964`) |
| **Tier 2e** | `atlas_v1_shards_odbl_1.zip` | **10** anonymized shards | **ODbL 1.0** | Permitted w/ attribution + Share-Alike | ANEEL Brazilian Electricity Regulatory Agency Open Data emergency occurrences (2017–2026) |
| **Tier 2f** | `atlas_v1_shards_cc_by_nc_sa_3_noncommercial.zip` | **14** anonymized shards | **CC BY-NC-SA 3.0** | **PROHIBITED (Non-Commercial Only)** | SocioPatterns wearable proximity networks (Primary School, High School, Hospital, Workplace, Conference, Malawi, Kenya, South Africa, Baboons, etc.) |
| **Tier 3** | `atlas_v1_restricted_datasets_manifest.json` | **1,401** non-redistributed records | Per-upstream terms | Check upstream | Machine-readable provenance, exclusion rationale, upstream URLs/DOIs, and reconstruction guide (zero raw event rows redistributed; all coarse metrics present in Tier 1) |

---

## Verified Upstream License Matrix (Key Repositories & Exclusions)

### Redistributed in Tier 2 (Explicitly Cleared, Anonymized Event Shards — 136 Shards)

| Repository / Source | Shards | Verified License | Verification Source (2026-12-10) | Zenodo Bundle |
| :--- | ---: | :--- | :--- | :--- |
| Dryad (9 biological, ecological & robot-swarm panels) | 43 | **CC0 1.0** | Mandatory Dryad CC0 policy (`10.5061/dryad.*`) | `atlas_v1_shards_cc0_public_domain.zip` |
| NOAA GOES-R GLM / USGS ScienceBase / NASA IVS | 11 | **USGov-PD** | 17 U.S.C. § 105 U.S. Government works | `atlas_v1_shards_cc0_public_domain.zip` |
| DataSF Fire/EMS Unit Responses (`nuek-vuh3`) | 1 | **PDDL 1.0** | DataSF Views API (`license.name`) | `atlas_v1_shards_cc0_public_domain.zip` |
| Zenodo Ecological Pollination (`4744654`) | 1 | **CC0 1.0** | Zenodo REST API (`/api/records/4744654`) | `atlas_v1_shards_cc0_public_domain.zip` |
| NUWiNS 5G Multi-Carrier (`pam2025`) | 1 | **CC0 1.0** | GitHub REST API (`spdx_id: CC0-1.0`) | `atlas_v1_shards_cc0_public_domain.zip` |
| LANL Cyber1 (`csr.lanl.gov/data/cyber1/`) | 1 | **CC0 1.0** | LANL Cyber Security Research CC0 dedication | `atlas_v1_shards_cc0_lanl_cyber1.zip` |
| Open University OULAD (22 course-presentations) | 22 | **CC BY 4.0** | Kuzilek et al., *Sci. Data* 2017 (`10.1038/sdata.2017.171`) | `atlas_v1_shards_cc_by_4.zip` |
| Zenodo Paneth-Cell Organoids (`21320892`) | 16 | **CC BY 4.0** | Zenodo REST API (`/api/records/21320892`) | `atlas_v1_shards_cc_by_4.zip` |
| OCEL 2.0 Standard (`8430332`, `13365584`, `14228751`, `16811928`, `18334093`) | 5 | **CC BY 4.0** | Zenodo REST API (all 5 verified `cc-by-4.0`) | `atlas_v1_shards_cc_by_4.zip` |
| Zenodo Hill of Towie (`20204946`), WDSEventDB (`17547955`), Heavy Clay (`17855209`), ORBITAAL (`12581515`) | 4 | **CC BY 4.0** | Zenodo REST API (all 4 verified `cc-by-4.0`) | `atlas_v1_shards_cc_by_4.zip` |
| 4TU Quantum Entanglement Stack (`10.4121/16912522`) | 1 | **CC BY 4.0** | 4TU.ResearchData API (`v2/articles/16912522`) | `atlas_v1_shards_cc_by_4.zip` |
| UCI Online Retail II (`10.24432/C5CG6D`), UCDP GED, GWOSC GWTC, GBIF NEON Ticks, EuPPollNet | 5 | **CC BY 4.0** | Official portals & GBIF API (`by/4.0/legalcode`) | `atlas_v1_shards_cc_by_4.zip` |
| Pierre Auger Observatory Open Data (`10488964`) | 1 | **CC BY-SA 4.0** | Zenodo REST API (`/api/records/10488964`) | `atlas_v1_shards_cc_by_sa_4.zip` |
| ANEEL Brazilian Power-Grid Open Data (2017–2026) | 10 | **ODbL 1.0** | ANEEL Open Data Portal (`dadosabertos.aneel.gov.br`) | `atlas_v1_shards_odbl_1.zip` |
| SocioPatterns Wearable Proximity Networks | 14 | **CC BY-NC-SA 3.0** | SocioPatterns Collaboration (Non-Commercial) | `atlas_v1_shards_cc_by_nc_sa_3_noncommercial.zip` |

### Intentionally Excluded from Tier-2 Event Redistribution (Tier-1 Derived Metrics + Tier-3 Instructions Only)

| Repository / Category | Records | Reason for Exclusion from Event Redistribution | How to Reconstruct |
| :--- | ---: | :--- | :--- |
| **PhysioNet Clinical** (MIMIC-IV v3.1, MIMIC-IV-ED v2.2, eICU-CRD v2.0, INSPIRE, CEKG) | 5 | Credentialed Health Data DUA — redistribution strictly prohibited | Complete CITI training & PhysioNet DUA; fetch from PhysioNet DOIs |
| **KONECT** (`920`) & **Network Repository** (`115`) | 1,035 | Aggregators of heterogeneous third-party graphs with mixed, proprietary, NC, or unspecified upstream licenses | Download individual graphs directly from `konect.cc` / `networkrepository.com` after verifying upstream rights |
| **SNAP**, **TGB**, **DGB / DyGLib**, **Cornell Temporal Hypergraphs**, **Hypergraphx-data**, **Legacy TKG** | 65 | Repackaged multi-source academic benchmarks with heterogeneous or unspecified upstream redistribution rights | Download directly from SNAP, TGB, Zenodo `7213796`, Cornell, or Hypergraphx |
| **Global Fishing Watch** (`6`) | 6 | GFW API v3 Terms of Use (vessel-level non-commercial API terms) | Register free GFW API v3 token and query 2024 encounters/fishing/gaps |
| **CRAWDAD / IEEE DataPort** (`8`) | 8 | IEEE DataPort / CRAWDAD terms restrict third-party redistribution | Download directly from IEEE DataPort with free account |
| **Citi Bike**, **StatsBomb Open Data**, **Kaggle (NFL / Elliptic)** | 4 | Custom provider user agreements prohibiting third-party redistribution | Accept provider agreement and download directly from upstream |
| **UNSW Cybersecurity / IoT**, **Stratosphere IoT-23**, **Stanford Flu**, **Illinois Honeybee**, **4TU BPI Sepsis/Travel** | 12 | Academic-only, fallback 4TU General Terms, or CC BY-NC terms without blanket redistribution | Obtain directly from institutional portals linked in manifest |
| **Unspecified API Licenses** (`zenodo:14669616` Bluesky, `figshare:24171927/26877640`, `datagovau:imos`, `ISC-EHB`, GitHub repos without `LICENSE`, `Utah HIVE`) | 112 | Upstream API returned `license: null` / `notspecified` / policy-only attribution without explicit open license | Review upstream portal terms directly; URLs/DOIs pinned in manifest |
| **Metadata / Static Boundary Records** | 154 | Not timestamped event streams (`export_content = metadata_only`) | Catalogued for census completeness in Tier 1 |

---

## Companion Biological & Neural Datasets (Independent Benchmarks)

- **Stroeymeyt *et al.* (2018) Ant Pathogen Transmission (*Science*, Zenodo `10.5281/zenodo.1480665`):** Verified **CC BY 4.0** via Zenodo API. Colony-level (`22` colonies) and anonymized worker-level (`2,061` untreated ants) qPCR and exposure summaries are bundled in Tier 1 (`data/stroeymeyt2018_*.csv`); raw 24.7 GB tracking frames remain at Zenodo `1480665`.
- **International Brain Laboratory (IBL) Neuropixels Map (*Nature* 2025, `10.1038/s41586-025-09235-0`):** **CC BY 4.0**. Session-level coarsening curves and independent single-unit ISI surrogate summaries (`21` sessions) are bundled in Tier 1 (`data/neural_*.csv`); raw spike trains are accessed via the public IBL ONE-api.

---

## Disclaimer

This license audit reflects upstream API and portal metadata verified on **2026-12-10** for scientific transparency and legal hygiene; it is **not legal advice**. Downstream users—particularly for commercial applications—must consult the authoritative upstream license URLs linked above and in each bundle's `LICENSE.txt` and `ATTRIBUTION.md`.
