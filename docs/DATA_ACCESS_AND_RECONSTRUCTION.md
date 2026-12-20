> **Historical v1.0 document.** For the corrected Atlas, use the [v1.1 guidance](atlas_v1.1/DATA_ACCESS_AND_RECONSTRUCTION.md), [corrections](atlas_v1.1/CORRECTIONS.md) and [credits](atlas_v1.1/SOURCE_CREDITS.csv). See the [permanent Atlas DOI](https://doi.org/10.5281/zenodo.25033849) for the current release.

# Data Access & Reconstruction Guide for Excluded / Restricted Datasets (Tier 3)

**Published Zenodo Release:** Temporal Network Atlas v1.0 — <https://zenodo.org/records/25033850> (DOI [`10.5281/zenodo.25033850`](https://doi.org/10.5281/zenodo.25033850)).

While **Tier 1** (`atlas_v1_catalogue_and_derived_metrics.zip`, CC BY 4.0) provides complete **coarse-grained derived metrics, structural descriptors, waiting-time fits, multiplicity spectra, spreading benchmarks, and perturbation summaries for all 1,537 catalogued records**, raw event shards for **1,401 records** are intentionally omitted from Tier-2 redistribution to respect upstream licenses, credentialed Data Use Agreements (DUAs), and provider Terms of Use.

Every excluded record is listed in machine-readable JSON in [`atlas_v1_restricted_datasets_manifest.json`](https://zenodo.org/records/25033850/files/atlas_v1_restricted_datasets_manifest.json) with its `dataset_id`, `repository`, `license_spdx`, `exclusion_reason`, `upstream_url`, `doi`, and `citation`.

---

## Quick Retrieval & Reconstruction Recipes by Upstream Archive

### 1. Credentialed Clinical Repositories (PhysioNet — 5 records)
- **Datasets:** `physionet:mimiciv-3.1-clinical-events` (`10.13026/kpb9-mt58`), `physionet:mimic-iv-ed-2.2-events` (`10.13026/5ntk-km72`), `physionet:mimic-iv-ext-cekg-1.0.0` (`10.13026/qr9d-6t52`), `physionet:eicu-crd-2.0-clinical-events`, `physionet:inspire-1.4.2-perioperative-events`.
- **Access procedure:**
  1. Complete CITI *Data or Specimens Only Research* training and obtain PhysioNet credentialed status at <https://physionet.org/>.
  2. Sign the PhysioNet Credentialed Health Data License 1.5.0 for each database.
  3. Download locally via `wget --user <physionet_user> --ask-password` from the official PhysioNet DOI landing pages.
  4. Never upload or redistribute derived patient-level event streams; only aggregate statistics (such as our Tier-1 summaries) may be shared publicly.

### 2. Large Multi-Source Graph Aggregators (KONECT, Network Repository, SNAP, Hypergraphx, Cornell)
- **KONECT (`920` records):** <http://konect.cc/networks/> (each record's exact URL is in `atlas_v1_restricted_datasets_manifest.json`). Verify each constituent dataset's original upstream terms before downloading.
- **Network Repository (`115` records):** <https://networkrepository.com/> (dynamic networks collection).
- **Stanford SNAP (`15` records):** <https://snap.stanford.edu/data/> (e.g., `sx-stackoverflow`, `CollegeMsg`, `email-Eu-core-temporal`, `act-mooc`, `ERC20-stablecoins`).
- **Cornell Temporal Hypergraphs (`17` records):** <https://www.cs.cornell.edu/~arb/data/> (e.g., `contact-high-school`, `contact-primary-school`, `NDC-classes`, `congress-bills`, `threads-stack-overflow`).
- **Temporal Graph Benchmark (TGB / TGB 2.0, `17` records):** Install the official `py-tgb` package (`pip install py-tgb`) and fetch via <https://tgb.complexdatalab.com/>.
- **DGB / DyGLib (`6` records):** Official Zenodo archive <https://zenodo.org/records/7213796>.
- **Hypergraphx-data (`8` records):** <https://hgx-team.github.io/hypergraphx-data/>.

### 3. Provider-Agreement & API-Gated Portals
- **Global Fishing Watch (`6` records, 2024 maritime panel):** Create a free API v3 key at <https://globalfishingwatch.org/our-apis/documentation/docs/v3/events> and query 2024 encounter, fishing, AIS-gap, loitering, and port-visit events under GFW Terms of Use.
- **CRAWDAD / IEEE DataPort (`8` records):** Sign in with a free IEEE DataPort account at <https://ieee-dataport.org/open-access/crawdad-uoihaggle> (and linked CRAWDAD archives).
- **Citi Bike System Data (`1` record):** Accept Citi Bike Data License Agreement at <https://citibikenyc.com/system-data>.
- **StatsBomb Open Data (`1` record):** Accept StatsBomb User Agreement at <https://github.com/statsbomb/open-data>.
- **Kaggle (NFL Big Data Bowl 2025, Elliptic Bitcoin AML):** Download via `kaggle competitions/datasets download` after accepting competition/dataset rules.
- **UNSW Bot-IoT / ToN-IoT / IoT Traffic (`3` records) & Stratosphere IoT-23 (`1` record):** Obtain directly from UNSW Canberra (<https://research.unsw.edu.au/projects/bot-iot-dataset>) and Stratosphere Lab (<https://www.stratosphereips.org/datasets-iot23>) for academic research.
- **4TU.ResearchData BPI Challenge (`2` records):** Download from <https://data.4tu.nl/articles/_/12707639/1> (4TU General Terms) and <https://data.4tu.nl/articles/dataset/BPI_Challenge_2020_Travel_Permit_Data/12718178/1> (CC BY-NC 4.0).
- **Illinois Honeybee Trophallaxis (`2` records):** Obtain from Illinois Data Bank (<https://databank.illinois.edu/datasets/IDB-2712449>, Gernat et al. *PNAS* 2018 / Choi et al. 2019).

### 4. Independent Biological & Neural Benchmarks
- **Stroeymeyt *et al.* (2018) Ant Tracking (24.7 GB, CC BY 4.0):** Download raw tracking & metadata from <https://doi.org/10.5281/zenodo.1480665> into `$TNC_STROEYMEYT_DIR` and run `python -m experiments.run_suite --group biology`. Note that all derived colony- and worker-level qPCR/exposure tables (`22` colonies, `2,061` ants) are **already included** in Tier 1 and in the GitHub repo's `data/` directory, enabling instant reproduction of the biological cross-cohort holdouts (`reproduce_core_from_raw.py`).
- **IBL Brain-Wide Neuropixels Map (21 sessions, CC BY 4.0):** Stream spike trains via the official `ONE-api` (<https://data.internationalbrainlab.org/>). Precomputed 21-session coarsening curves and single-unit ISI surrogate summaries are already bundled in Tier 1 (`data/neural_*.csv`).

---

## Normalizing Reconstructed Streams into the Atlas CSR NPZ Schema

Once you download any Tier-3 upstream file locally, convert it into the uniform Temporal Network Atlas `.npz` schema using `temporal_curvature.shards.make_csr`:

```python
import json, numpy as np
from temporal_curvature.shards import make_csr

# times: 1-D float64 timestamps (in seconds), groups: list of node-ID tuples per event
time, ptr, flat, n = make_csr(times, groups)
np.savez_compressed(
    "my_reconstructed_shard.npz",
    time=time,
    end=np.empty(0, dtype=np.float64),
    src=np.empty(0, dtype=np.int64),
    dst=np.empty(0, dtype=np.int64),
    weight=np.ones(len(time), dtype=np.float32),
    layer=np.empty(0, dtype=np.int32),
    phase=np.empty(0, dtype=np.int32),
    event_ptr=ptr,
    event_nodes=flat,
    event_roles=np.empty(0, dtype=np.int32),
    node_external_id=np.array([], dtype="<U1"),
    layer_labels=np.array([], dtype="<U1"),
    phase_labels=np.array([], dtype="<U1"),
    metadata_json=np.array(json.dumps({"dataset_id": "custom:example", "n_nodes": n})),
)
```

Place reconstructed shards under `$TNC_ATLAS_DIR/01_Processed_networks/<Domain>/` and run any benchmark in [`AI-MathPhys/temporal-network-curvature`](https://github.com/AI-MathPhys/temporal-network-curvature) via `python -m experiments.run_suite`.
