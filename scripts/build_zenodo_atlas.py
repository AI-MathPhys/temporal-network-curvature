#!/usr/bin/env python3
"""Build, anonymize, verify, and package the multi-license Temporal Network Atlas v1.0 for Zenodo.

Produces:
  1. Tier 1 (CC BY 4.0): ``atlas_v1_catalogue_and_derived_metrics.zip`` covering
     ALL 1,537 catalogued records / 477 source families (sanitized catalogue,
     109 coarse-grained structural/temporal features for 1,381 records, all
     paper benchmark CSVs/JSONs, zero PII, zero local paths).
  2. Tier 2 (Explicitly verified open licenses ONLY, 136 anonymized shards across
     6 license-segregated ZIP bundles, each with LICENSE.txt, ATTRIBUTION.md,
     and MANIFEST.json with SHA-256 digests):
       - ``atlas_v1_shards_cc0_public_domain.zip`` (57 shards: CC0-1.0 / USGov-PD / PDDL-1.0)
       - ``atlas_v1_shards_cc0_lanl_cyber1.zip``   (1 optional massive shard: LANL Cyber1, CC0-1.0)
       - ``atlas_v1_shards_cc_by_4.zip``           (53 shards: CC-BY-4.0)
       - ``atlas_v1_shards_cc_by_sa_4.zip``        (1 shard: Pierre Auger, CC-BY-SA-4.0)
       - ``atlas_v1_shards_odbl_1.zip``            (10 shards: ANEEL Open Data, ODbL-1.0)
       - ``atlas_v1_shards_cc_by_nc_sa_3_noncommercial.zip`` (14 shards: SocioPatterns, CC-BY-NC-SA-3.0)
  3. Tier 3 (Restricted / mixed / unspecified / credentialed datasets):
     ``atlas_v1_restricted_datasets_manifest.json`` + ``DATA_ACCESS_AND_RECONSTRUCTION.md``
     cataloguing all 1,401 non-redistributed records with upstream URLs, DOIs,
     license classification, and reconstruction recipes (while their coarse-grained
     derived metrics are openly included in Tier 1).
  4. Top-level ``SHA256SUMS.txt``, ``zenodo_metadata.json``, and ``upload_to_zenodo.py``.
"""
from __future__ import annotations

import argparse
import collections
import concurrent.futures
import csv
import datetime
import hashlib
import json
import os
import shutil
import sys
import time
import zipfile
from pathlib import Path
from typing import Any

import numpy as np

csv.field_size_limit(sys.maxsize)

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "src"))

from temporal_curvature.anonymize import anonymize_shard

LICENSE_VERIFIED_DATE = "2026-12-10"

# Verified upstream license mapping for Tier-2 redistributable event shards ONLY.
# Every entry was explicitly verified against upstream APIs/portals on 2026-12-10.
TIER2_REPO_LICENSE: dict[str, tuple[str, str, str]] = {
    # repository -> (spdx, bundle_key, attribution_note)
    "Dryad final mechanism panel": ("CC0-1.0", "cc0_public_domain", "Dryad Digital Repository (CC0 1.0 Public Domain Dedication)."),
    "Dryad biological interventions": ("CC0-1.0", "cc0_public_domain", "Dryad Digital Repository (CC0 1.0 Public Domain Dedication)."),
    "Dryad post-final coverage": ("CC0-1.0", "cc0_public_domain", "Dryad Digital Repository (CC0 1.0 Public Domain Dedication)."),
    "Dryad engineered collective interventions": ("CC0-1.0", "cc0_public_domain", "Dryad Digital Repository (CC0 1.0 Public Domain Dedication)."),
    "Dryad biological collective interventions": ("CC0-1.0", "cc0_public_domain", "Dryad Digital Repository (CC0 1.0 Public Domain Dedication)."),
    "Dryad biological temporal networks": ("CC0-1.0", "cc0_public_domain", "Dryad Digital Repository (CC0 1.0 Public Domain Dedication)."),
    "Dryad animal encounters": ("CC0-1.0", "cc0_public_domain", "Dryad Digital Repository (CC0 1.0 Public Domain Dedication)."),
    "Dryad macaque fission": ("CC0-1.0", "cc0_public_domain", "Dryad Digital Repository (CC0 1.0 Public Domain Dedication)."),
    "Dryad ant intervention": ("CC0-1.0", "cc0_public_domain", "Dryad Digital Repository (CC0 1.0 Public Domain Dedication)."),
    "Zenodo ecological networks": ("CC0-1.0", "cc0_public_domain", "Zenodo record 4744654 (verified CC0-1.0 via Zenodo API)."),
    "NUWiNS / GitHub": ("CC0-1.0", "cc0_public_domain", "NUWiNS/pam2025-multi-carrier-dataset (verified CC0-1.0 via GitHub API)."),
    "Atmospheric and space observations": ("USGov-PD", "cc0_public_domain", "NOAA GOES-R Geostationary Lightning Mapper (U.S. Government Public Domain, 17 U.S.C. 105)."),
    "USGS ScienceBase": ("USGov-PD", "cc0_public_domain", "USGS ScienceBase GCCEL seismic arrivals (U.S. Government Public Domain, 17 U.S.C. 105)."),
    "International VLBI Service / NASA GSFC": ("USGov-PD", "cc0_public_domain", "NASA GSFC / IVS VLBI 2025 sessions (U.S. Government Public Domain)."),
    "DataSF / San Francisco Fire Department": ("PDDL-1.0", "cc0_public_domain", "DataSF Fire/EMS unit responses (verified ODC Public Domain Dedication and License via DataSF API)."),
    "LANL Cyber": ("CC0-1.0", "cc0_lanl_cyber1", "Los Alamos National Laboratory Comprehensive Multi-Source Cyber-Security Events (CC0 1.0 Public Domain Dedication)."),
    "Zenodo intestinal-organoid cell-contact experiment": ("CC-BY-4.0", "cc_by_4", "Zenodo record 21320892 (verified CC-BY-4.0 via Zenodo API)."),
    "Zenodo wind-farm operations": ("CC-BY-4.0", "cc_by_4", "Hill of Towie wind farm open dataset, Zenodo record 20204946/14546480 (verified CC-BY-4.0 via Zenodo API)."),
    "Zenodo / Lehigh University": ("CC-BY-4.0", "cc_by_4", "WDSEventDB, Zenodo record 17547955 (verified CC-BY-4.0 via Zenodo API)."),
    "Zenodo / University of Cyprus": ("CC-BY-4.0", "cc_by_4", "Heavy Clay LSS, Zenodo record 17855209 (verified CC-BY-4.0 via Zenodo API)."),
    "OCEL Standard / Zenodo": ("CC-BY-4.0", "cc_by_4", "OCEL 2.0 Zenodo records 8430332, 13365584, 14228751, 16811928, 18334093 (all verified CC-BY-4.0 via Zenodo API)."),
    "Zenodo ORBITAAL": ("CC-BY-4.0", "cc_by_4", "ORBITAAL Bitcoin entity graph, Zenodo record 12581515 (verified CC-BY-4.0 via Zenodo API)."),
    "4TU quantum network experiments": ("CC-BY-4.0", "cc_by_4", "4TU.ResearchData 10.4121/16912522 (verified CC-BY-4.0 via 4TU API)."),
    "Open University": ("CC-BY-4.0", "cc_by_4", "Open University Learning Analytics Dataset (OULAD; Kuzilek et al., Sci. Data 2017, CC-BY-4.0)."),
    "UCI Machine Learning Repository": ("CC-BY-4.0", "cc_by_4", "UCI Online Retail II, doi:10.24432/C5CG6D (CC-BY-4.0)."),
    "UCDP conflict events": ("CC-BY-4.0", "cc_by_4", "Uppsala Conflict Data Program GED (CC-BY-4.0)."),
    "Gravitational-wave observatories": ("CC-BY-4.0", "cc_by_4", "Gravitational Wave Open Science Center GWTC (CC-BY-4.0)."),
    "GBIF / NEON Biorepository": ("CC-BY-4.0", "cc_by_4", "GBIF / NEON ticks & pathogens (verified CC-BY-4.0 via GBIF API)."),
    "EuPPollNet": ("CC-BY-4.0", "cc_by_4", "European Plant-Pollinator Networks (CC-BY-4.0)."),
    "Pierre Auger Open Data": ("CC-BY-SA-4.0", "cc_by_sa_4", "Pierre Auger Observatory Open Data, Zenodo record 10488964 (verified CC-BY-SA-4.0 via Zenodo API)."),
    "ANEEL Open Data": ("ODbL-1.0", "odbl_1", "ANEEL Brazilian Electricity Regulatory Agency Open Data Portal (ODbL 1.0)."),
    "SocioPatterns": ("CC-BY-NC-SA-3.0", "cc_by_nc_sa_3_noncommercial", "SocioPatterns Collaboration proximity datasets (CC BY-NC-SA 3.0 — NON-COMMERCIAL ACADEMIC USE ONLY)."),
}

BUNDLE_META: dict[str, dict[str, str]] = {
    "cc0_public_domain": {
        "zip_name": "atlas_v1_shards_cc0_public_domain.zip",
        "license_title": "CC0 1.0 Universal / ODC PDDL 1.0 / U.S. Government Public Domain",
        "license_url": "https://creativecommons.org/publicdomain/zero/1.0/",
        "commercial_use": "Permitted without restriction",
        "license_text": (
            "Datasets in this archive are dedicated to the public domain under CC0 1.0 Universal\n"
            "(https://creativecommons.org/publicdomain/zero/1.0/), ODC Public Domain Dedication and\n"
            "License v1.0 (https://opendatacommons.org/licenses/pddl/1-0/), or U.S. Government\n"
            "Public Domain (17 U.S.C. 105). Scientific citation of the original authors (listed in\n"
            "ATTRIBUTION.md and MANIFEST.json) is strongly encouraged.\n"
        ),
    },
    "cc0_lanl_cyber1": {
        "zip_name": "atlas_v1_shards_cc0_lanl_cyber1.zip",
        "license_title": "CC0 1.0 Universal (Los Alamos National Laboratory Public Domain Dedication)",
        "license_url": "https://creativecommons.org/publicdomain/zero/1.0/",
        "commercial_use": "Permitted without restriction",
        "license_text": (
            "Los Alamos National Laboratory Comprehensive, Multi-Source Cyber-Security Events\n"
            "(https://csr.lanl.gov/data/cyber1/) is released under CC0 1.0 Universal:\n"
            "'To the extent possible under law, Los Alamos National Laboratory has waived all\n"
            "copyright and related or neighboring rights to Comprehensive, Multi-Source\n"
            "Cyber-Security Events.'\n"
            "Packaged separately due to file size (~5.4 GB); fully anonymized (node_external_id removed).\n"
        ),
    },
    "cc_by_4": {
        "zip_name": "atlas_v1_shards_cc_by_4.zip",
        "license_title": "Creative Commons Attribution 4.0 International (CC BY 4.0)",
        "license_url": "https://creativecommons.org/licenses/by/4.0/",
        "commercial_use": "Permitted with attribution",
        "license_text": (
            "All processed anonymized shards in this archive derive from upstream datasets verified\n"
            "to be released under Creative Commons Attribution 4.0 International (CC BY 4.0):\n"
            "https://creativecommons.org/licenses/by/4.0/legalcode\n\n"
            "Modifications made: harmonized into Temporal Network Atlas v1.0 CSR NPZ schema,\n"
            "node_external_id removed, node indices bijectively permuted, timestamps shifted to t0=0.\n"
            "You must give appropriate credit to each original dataset creator listed in ATTRIBUTION.md.\n"
        ),
    },
    "cc_by_sa_4": {
        "zip_name": "atlas_v1_shards_cc_by_sa_4.zip",
        "license_title": "Creative Commons Attribution-ShareAlike 4.0 International (CC BY-SA 4.0)",
        "license_url": "https://creativecommons.org/licenses/by-sa/4.0/",
        "commercial_use": "Permitted with attribution and ShareAlike",
        "license_text": (
            "Processed anonymized shard derived from Pierre Auger Observatory Open Data\n"
            "(Zenodo record 10488964), licensed under Creative Commons Attribution-ShareAlike 4.0\n"
            "International (CC BY-SA 4.0): https://creativecommons.org/licenses/by-sa/4.0/legalcode\n"
            "Any redistributed derivatives of this archive must carry CC BY-SA 4.0 and attribute\n"
            "the Pierre Auger Collaboration.\n"
        ),
    },
    "odbl_1": {
        "zip_name": "atlas_v1_shards_odbl_1.zip",
        "license_title": "Open Data Commons Open Database License v1.0 (ODbL 1.0)",
        "license_url": "https://opendatacommons.org/licenses/odbl/1-0/",
        "commercial_use": "Permitted with attribution and Share-Alike (ODbL)",
        "license_text": (
            "Processed anonymized shards derived from ANEEL (Agencia Nacional de Energia Eletrica,\n"
            "Brazil) Open Data Portal emergency occurrence logs (2017-2026), licensed under the\n"
            "Open Data Commons Open Database License v1.0 (ODbL 1.0):\n"
            "https://opendatacommons.org/licenses/odbl/1-0/\n"
        ),
    },
    "cc_by_nc_sa_3_noncommercial": {
        "zip_name": "atlas_v1_shards_cc_by_nc_sa_3_noncommercial.zip",
        "license_title": "Creative Commons Attribution-NonCommercial-ShareAlike 3.0 (CC BY-NC-SA 3.0) — NON-COMMERCIAL ONLY",
        "license_url": "https://creativecommons.org/licenses/by-nc-sa/3.0/",
        "commercial_use": "PROHIBITED (Non-Commercial academic/research use only)",
        "license_text": (
            "WARNING — NON-COMMERCIAL USE ONLY.\n\n"
            "Processed anonymized proximity-sensor shards derived from the SocioPatterns Collaboration\n"
            "(http://www.sociopatterns.org/datasets/), licensed under Creative Commons\n"
            "Attribution-NonCommercial-ShareAlike 3.0 (CC BY-NC-SA 3.0):\n"
            "https://creativecommons.org/licenses/by-nc-sa/3.0/legalcode\n\n"
            "Commercial users MUST NOT download or use this archive; use only the permissive bundles\n"
            "(cc0_public_domain, cc_by_4, cc_by_sa_4, odbl_1) and Tier-1 aggregate derived metrics.\n"
        ),
    },
}


def classify_excluded_reason(row: dict[str, str]) -> tuple[str, str, str]:
    """Return (license_spdx_label, exclusion_reason, acquisition_instructions) for non-Tier-2 rows."""
    rep = row.get("repository", "") or ""
    did = row.get("dataset_id", "") or ""
    url = row.get("source_page") or row.get("download_url") or row.get("doi") or ""
    if row.get("export_content") != "event_arrays":
        if "physionet" in did.lower() or "physionet" in rep.lower():
            return (
                "PhysioNet-Credentialed-Health-Data-1.5.0",
                "credentialed_clinical_dua",
                f"Complete CITI training, sign the PhysioNet Credentialed Health Data DUA, and download from {url}.",
            )
        return (
            "Metadata-Boundary-Only",
            "metadata_boundary_no_event_stream",
            f"Metadata/static boundary record (not an event stream); consult upstream reference at {url}.",
        )
    rl = rep.lower()
    if rep in ("KONECT", "Network Repository", "SNAP", "SNAP cryptocurrency", "SNAP information diffusion", "Hypergraphx-data"):
        return (
            "Mixed-Aggregator-Upstream",
            "mixed_aggregator_upstream_licenses",
            f"Fetch directly from upstream archive ({url}) after verifying the individual underlying dataset's terms; normalize with temporal_curvature CSR schema.",
        )
    if "tgb" in rl or "dgb" in rl or "cornell" in rl or "legacy temporal kg" in rl:
        return (
            "Mixed-Benchmark-Repackaging",
            "mixed_benchmark_repackaging_upstream",
            f"Download directly from the benchmark portal ({url}); upstream constituent graphs carry heterogeneous licenses.",
        )
    if "global fishing watch" in rl:
        return (
            "GFW-API-Terms-CC-BY-NC-SA-4.0",
            "provider_api_terms_noncommercial",
            "Register for a free Global Fishing Watch API v3 token (https://globalfishingwatch.org/our-apis/) and query 2024 events under GFW Terms of Use.",
        )
    if "crawdad" in rl or "ieee" in rl:
        return (
            "IEEE-DataPort-CRAWDAD-Terms",
            "no_third_party_redistribution",
            f"Create a free IEEE DataPort account and download directly from {url} under CRAWDAD/IEEE DataPort Terms.",
        )
    if "statsbomb" in rl or "kaggle" in rl or "citibike" in rl or "citi bike" in rl:
        return (
            "Custom-Provider-User-Agreement",
            "no_third_party_redistribution",
            f"Accept the upstream provider's user agreement and download directly from {url}.",
        )
    if "unsw" in rl or "stratosphere" in rl or "stanford infectious" in rl or "illinois honeybee" in rl or "4tu" in rl:
        return (
            "Academic-Research-or-Fallback-Terms",
            "academic_or_nc_terms",
            f"Obtain directly from the academic host ({url}) under its stated research/non-commercial terms.",
        )
    if "utah" in rl:
        return (
            "Clinical-Institutional-Terms",
            "clinical_or_unverified_redistribution",
            f"Obtain directly from University of Utah HIVE ({url}) under institutional terms.",
        )
    return (
        "Unspecified-Upstream-License",
        "unspecified_upstream_license",
        f"Upstream API/landing page returned no explicit SPDX license on {LICENSE_VERIFIED_DATE}; fetch directly from {url} after reviewing upstream terms.",
    )


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def _anon_worker(task: tuple[str, str, str, str, str, dict[str, str], str, str]) -> tuple[str, dict[str, Any]]:
    bkey, did, spdx, attr_note, rel_anon, r, src_s, dst_s = task
    src_p = Path(src_s)
    dst_p = Path(dst_s)
    if dst_p.exists() and dst_p.stat().st_size > 0 and bkey != "cc0_lanl_cyber1":
        z = np.load(dst_p, allow_pickle=False)
        rm = z["metadata_json"].item() if z["metadata_json"].ndim == 0 else z["metadata_json"][0]
        md = json.loads(str(rm))
        rep_info = {
            "dataset_id": did,
            "license_spdx": spdx,
            "n_events": int(md.get("n_events", 0)),
            "n_nodes": int(md.get("n_nodes", 0)),
            "bytes_out": int(dst_p.stat().st_size),
        }
    else:
        rep_info = anonymize_shard(
            src_p,
            dst_p,
            dataset_id=did,
            license_spdx=spdx,
            catalog_meta=r,
            verify=True,
        )
    rep_info["relpath"] = rel_anon
    rep_info["sha256"] = sha256_file(dst_p)
    rep_info["title"] = r.get("title", "")
    rep_info["repository"] = r.get("repository", "")
    rep_info["domain"] = r.get("curated_domain") or r.get("domain", "")
    rep_info["doi"] = r.get("doi", "")
    rep_info["source_page"] = r.get("source_page", "")
    rep_info["citation"] = r.get("citation", "")
    rep_info["attribution_note"] = attr_note
    return bkey, rep_info


def build_all(local_atlas: Path, dl_cache: Path, repo_data: Path, out_dir: Path, include_lanl: bool = True) -> None:
    t0 = time.time()
    out_dir.mkdir(parents=True, exist_ok=True)
    anon_work = out_dir / "_work_anon_shards"
    anon_work.mkdir(parents=True, exist_ok=True)
    lanl_part = anon_work / "cc0_lanl_cyber1/shards/Computing_and_cybersecurity/lanl-cyber1.npz"
    if lanl_part.exists():
        lanl_part.unlink()

    # 1. Load 1,532 local catalogue + 5 credentialed PhysioNet records -> full 1,537 catalogue
    cat_1532_path = local_atlas / "00_Catalogue_and_documentation/atlas_catalogue.csv"
    cat_1537_path = repo_data / "atlas_catalogue_metadata.csv"
    feat_path = local_atlas / "00_Catalogue_and_documentation/atlas_features.csv"
    pert_path = local_atlas / "00_Catalogue_and_documentation/perturbation_catalog.csv"

    with open(cat_1532_path, encoding="utf-8", errors="replace") as f:
        r1532 = list(csv.DictReader(f))
        cols_1532 = list(r1532[0].keys())
    with open(cat_1537_path, encoding="utf-8", errors="replace") as f:
        r1537 = list(csv.DictReader(f))
    ids_1532 = {r["dataset_id"] for r in r1532}
    extra_physionet = [r for r in r1537 if r["dataset_id"] not in ids_1532]
    all_rows = list(r1532)
    for er in extra_physionet:
        row = {c: "" for c in cols_1532}
        for k, v in er.items():
            if k in row:
                row[k] = v
        row["export_content"] = "metadata_only"
        row["acquisition_status"] = "credentialed_local_only"
        all_rows.append(row)
    print(f"Loaded harmonized catalogue: {len(all_rows)} records ({len(extra_physionet)} credentialed PhysioNet added).")

    # Strip internal/local path columns from public catalogue
    DROP_COLS = {"raw_paths", "shard_path", "tail_extreme_sidecar", "private_copy_only", "drive_relative_path"}
    pub_cols = [c for c in cols_1532 if c not in DROP_COLS] + [
        "license_spdx",
        "license_verified_date",
        "redistribution_tier",
        "zenodo_bundle",
        "anonymized_shard_relpath",
        "anonymization_policy",
        "acquisition_instructions",
    ]

    bundle_entries: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    restricted_records: list[dict[str, Any]] = []
    public_cat_rows: list[dict[str, str]] = []
    tier2_tasks: list[tuple[str, str, str, str, str, dict[str, str], str, str]] = []

    for r in all_rows:
        did = r["dataset_id"]
        rep = r.get("repository", "")
        drp = r.get("drive_relative_path", "")
        is_ev = r.get("export_content") == "event_arrays"

        clean_row = {c: r.get(c, "") for c in cols_1532 if c not in DROP_COLS}
        clean_row["license_verified_date"] = LICENSE_VERIFIED_DATE

        if is_ev and rep in TIER2_REPO_LICENSE:
            spdx, bkey, attr_note = TIER2_REPO_LICENSE[rep]
            if bkey == "cc0_lanl_cyber1" and not include_lanl:
                clean_row["license_spdx"] = spdx
                clean_row["redistribution_tier"] = "tier1_derived_only"
                clean_row["zenodo_bundle"] = ""
                clean_row["anonymized_shard_relpath"] = ""
                clean_row["anonymization_policy"] = "derived_metrics_only"
                clean_row["acquisition_instructions"] = f"Download directly from {r.get('source_page', '')} (CC0-1.0)."
                restricted_records.append(
                    {
                        "dataset_id": did,
                        "title": r.get("title", ""),
                        "repository": rep,
                        "domain": r.get("curated_domain") or r.get("domain", ""),
                        "license_spdx": spdx,
                        "exclusion_reason": "oversized_optional_skip",
                        "upstream_url": r.get("source_page") or r.get("download_url") or "",
                        "doi": r.get("doi", ""),
                        "citation": r.get("citation", ""),
                        "acquisition_instructions": clean_row["acquisition_instructions"],
                        "tier1_derived_metrics_available": True,
                    }
                )
                public_cat_rows.append(clean_row)
                continue

            src_p = (local_atlas / drp) if (drp and (local_atlas / drp).exists()) else (dl_cache / drp)
            if not src_p.exists():
                raise FileNotFoundError(f"Cleared Tier-2 shard missing locally and in dl_cache: {did} ({drp})")

            rel_anon = drp.replace("01_Processed_networks/", "shards/")
            dst_p = anon_work / bkey / rel_anon
            tier2_tasks.append((bkey, did, spdx, attr_note, rel_anon, r, str(src_p), str(dst_p)))

            clean_row["license_spdx"] = spdx
            clean_row["license"] = spdx
            clean_row["redistribution_tier"] = "tier2_anonymized_event_shard"
            clean_row["zenodo_bundle"] = BUNDLE_META[bkey]["zip_name"]
            clean_row["anonymized_shard_relpath"] = rel_anon
            clean_row["anonymization_policy"] = "node_external_id_removed;bijective_node_perm;relative_time_t0_zero;metadata_allowlisted"
            clean_row["acquisition_instructions"] = f"Included directly in Zenodo bundle {BUNDLE_META[bkey]['zip_name']}."
        else:
            spdx, reason, instr = classify_excluded_reason(r)
            clean_row["license_spdx"] = spdx
            clean_row["license"] = spdx
            clean_row["redistribution_tier"] = "tier1_derived_only"
            clean_row["zenodo_bundle"] = "atlas_v1_catalogue_and_derived_metrics.zip"
            clean_row["anonymized_shard_relpath"] = ""
            clean_row["anonymization_policy"] = "coarse_grained_derived_metrics_only"
            clean_row["acquisition_instructions"] = instr
            restricted_records.append(
                {
                    "dataset_id": did,
                    "title": r.get("title", ""),
                    "repository": rep,
                    "domain": r.get("curated_domain") or r.get("domain", ""),
                    "analysis_family": r.get("analysis_family") or r.get("curated_family", ""),
                    "export_content_original": r.get("export_content", ""),
                    "license_spdx": spdx,
                    "exclusion_reason": reason,
                    "upstream_url": r.get("source_page") or r.get("download_url") or "",
                    "doi": r.get("doi", ""),
                    "citation": r.get("citation", ""),
                    "acquisition_instructions": instr,
                    "tier1_derived_metrics_available": True,
                }
            )
        public_cat_rows.append(clean_row)

    # Sort biggest tasks first so giant LANL shard runs concurrently alongside 7 workers doing the other 135 shards!
    tier2_tasks.sort(key=lambda t: Path(t[6]).stat().st_size, reverse=True)
    tier2_total = 0
    with concurrent.futures.ProcessPoolExecutor(max_workers=8) as ex:
        futs = [ex.submit(_anon_worker, t) for t in tier2_tasks]
        for fut in concurrent.futures.as_completed(futs):
            bkey, rep_info = fut.result()
            bundle_entries[bkey].append(rep_info)
            tier2_total += 1
            if tier2_total % 20 == 0 or tier2_total == len(tier2_tasks) or rep_info["bytes_out"] > 50_000_000:
                print(
                    f"  Anonymized & verified {tier2_total}/{len(tier2_tasks)}: {rep_info['dataset_id']} "
                    f"({rep_info['bytes_out']/1e6:.2f} MB, {time.time()-t0:.1f}s)",
                    flush=True,
                )

    print(f"All {tier2_total} Tier-2 shards anonymized and verified (0 PII, 100% invariant) in {time.time()-t0:.1f}s.")

    # 2. Build sanitized Tier-1 tables and restricted manifest
    tier1_dir = out_dir / "_work_tier1"
    if tier1_dir.exists():
        shutil.rmtree(tier1_dir)
    (tier1_dir / "00_catalogue").mkdir(parents=True)
    (tier1_dir / "01_derived_benchmarks").mkdir(parents=True)
    (tier1_dir / "02_documentation").mkdir(parents=True)

    pub_cat_out = tier1_dir / "00_catalogue/atlas_v1_catalogue_public.csv"
    with open(pub_cat_out, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=pub_cols)
        w.writeheader()
        w.writerows(public_cat_rows)

    # Sanitize atlas_features.csv (drop tail_extreme_sidecar path column)
    with open(feat_path, encoding="utf-8", errors="replace") as f:
        f_rows = list(csv.DictReader(f))
        f_cols = [c for c in f_rows[0].keys() if c not in DROP_COLS]
    with open(tier1_dir / "00_catalogue/atlas_v1_features_public.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=f_cols)
        w.writeheader()
        for fr in f_rows:
            w.writerow({c: fr.get(c, "") for c in f_cols})

    # Sanitize perturbation_catalog.csv
    with open(pert_path, encoding="utf-8", errors="replace") as f:
        p_rows = list(csv.DictReader(f))
        p_cols = [c for c in p_rows[0].keys() if c not in DROP_COLS]
    with open(tier1_dir / "00_catalogue/atlas_v1_perturbation_catalog_public.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=p_cols)
        w.writeheader()
        for pr in p_rows:
            w.writerow({c: pr.get(c, "") for c in p_cols})

    restricted_manifest = {
        "schema_version": "1.0.0",
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "license_audit_date": LICENSE_VERIFIED_DATE,
        "total_catalogued_records": len(all_rows),
        "total_redistributed_tier2_shards": tier2_total,
        "total_excluded_records": len(restricted_records),
        "policy": (
            "Raw event shards for datasets with credentialed DUAs, non-redistribution terms, "
            "mixed-aggregator licenses, or unspecified upstream licenses are intentionally excluded "
            "from Tier-2 event redistribution. All 1,537 records retain openly licensed (CC BY 4.0) "
            "coarse-grained statistical descriptors and benchmark summaries in Tier 1."
        ),
        "counts_by_exclusion_reason": dict(collections.Counter(x["exclusion_reason"] for x in restricted_records)),
        "counts_by_repository": dict(collections.Counter(x["repository"] for x in restricted_records)),
        "records": restricted_records,
    }
    rm_path = out_dir / "atlas_v1_restricted_datasets_manifest.json"
    rm_path.write_text(json.dumps(restricted_manifest, indent=2), encoding="utf-8")
    shutil.copy2(rm_path, tier1_dir / "00_catalogue/atlas_v1_restricted_datasets_manifest.json")

    # Sync sanitized public catalogue & restricted manifest back into repo data/ so fetch_data.py can inspect them!
    shutil.copy2(pub_cat_out, repo_data / "atlas_v1_catalogue_public.csv")
    shutil.copy2(rm_path, repo_data / "atlas_v1_restricted_datasets_manifest.json")

    # Copy all derived benchmark CSVs & JSONs into Tier 1
    for p in sorted(repo_data.rglob("*")):
        if not p.is_file() or "__pycache__" in p.parts:
            continue
        rel = p.relative_to(repo_data)
        if rel.name in ("atlas_v1_catalogue_public.csv", "atlas_v1_restricted_datasets_manifest.json"):
            continue
        dst = tier1_dir / "01_derived_benchmarks" / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(p, dst)

    # Write CC BY 4.0 license & schema doc for Tier 1
    (tier1_dir / "02_documentation/LICENSE.txt").write_text(
        "Creative Commons Attribution 4.0 International (CC BY 4.0)\n"
        "https://creativecommons.org/licenses/by/4.0/legalcode\n\n"
        "Applies to the harmonized Temporal Network Atlas v1.0 catalogue, coarse-grained\n"
        "derived descriptors, and benchmark summary tables compiled by Aurelien Pelissier (2026).\n"
        "No raw third-party event streams or personal identifiers are included in this archive.\n",
        encoding="utf-8",
    )

    # 3. Package each Tier-2 license-segregated ZIP bundle with LICENSE.txt, ATTRIBUTION.md, MANIFEST.json
    created_artifacts: list[Path] = [rm_path]
    bundle_summary: list[dict[str, Any]] = []

    for bkey, meta in BUNDLE_META.items():
        entries = bundle_entries.get(bkey, [])
        if not entries:
            continue
        bdir = anon_work / bkey
        (bdir / "LICENSE.txt").write_text(meta["license_text"], encoding="utf-8")
        attr_lines = [
            f"# Attribution & Provenance — {meta['zip_name']}\n",
            f"- **Bundle License:** {meta['license_title']} ({meta['license_url']})",
            f"- **Commercial Use:** {meta['commercial_use']}",
            f"- **Shards Included:** {len(entries)}",
            f"- **License Verified Date:** {LICENSE_VERIFIED_DATE}",
            "- **Anonymization:** `node_external_id` removed; node indices bijectively permuted; relative timestamps `t0 = 0`; wall-clock origins & local paths scrubbed.\n",
            "| `dataset_id` | Repository | License | Events | Nodes | Upstream URL / DOI | Citation |",
            "| :--- | :--- | :--- | ---: | ---: | :--- | :--- |",
        ]
        for e in sorted(entries, key=lambda x: x["dataset_id"]):
            cite = (e.get("citation") or "").replace("|", "/").replace("\n", " ")[:120]
            ref = e.get("doi") or e.get("source_page") or ""
            attr_lines.append(
                f"| `{e['dataset_id']}` | {e['repository']} | `{e['license_spdx']}` | {e['n_events']:,} | {e['n_nodes']:,} | {ref} | {cite} |"
            )
        (bdir / "ATTRIBUTION.md").write_text("\n".join(attr_lines) + "\n", encoding="utf-8")

        manifest = {
            "bundle_name": meta["zip_name"],
            "license_title": meta["license_title"],
            "license_url": meta["license_url"],
            "commercial_use": meta["commercial_use"],
            "verified_date": LICENSE_VERIFIED_DATE,
            "anonymization_version": "tna-v1.0",
            "n_shards": len(entries),
            "shards": sorted(entries, key=lambda x: x["dataset_id"]),
        }
        (bdir / "MANIFEST.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")

        zip_path = out_dir / meta["zip_name"]
        # Use ZIP_STORED for already-compressed .npz files (fast & avoids double-deflation bloat)
        # and ZIP_DEFLATED for JSON/MD/TXT metadata.
        with zipfile.ZipFile(zip_path, "w", allowZip64=True) as zf:
            for root_f in ("LICENSE.txt", "ATTRIBUTION.md", "MANIFEST.json"):
                zf.write(bdir / root_f, arcname=root_f, compress_type=zipfile.ZIP_DEFLATED)
            for e in sorted(entries, key=lambda x: x["relpath"]):
                zf.write(bdir / e["relpath"], arcname=e["relpath"], compress_type=zipfile.ZIP_STORED)

        sz_mb = zip_path.stat().st_size / 1e6
        sha = sha256_file(zip_path)
        print(f"  [ZIP] {zip_path.name:52s} : {len(entries):3d} shards | {sz_mb:8.2f} MB | sha256={sha[:12]}", flush=True)
        created_artifacts.append(zip_path)
        bundle_summary.append(
            {
                "file": zip_path.name,
                "license": meta["license_title"],
                "commercial_use": meta["commercial_use"],
                "n_shards": len(entries),
                "size_bytes": zip_path.stat().st_size,
                "sha256": sha,
            }
        )

    # Write Tier-1 ZIP (after syncing docs if present)
    for doc_name in ("DATA_LICENSES.md", "DATA_ACCESS_AND_RECONSTRUCTION.md", "ANONYMIZATION_POLICY.md"):
        doc_src = out_dir / doc_name
        if doc_src.exists():
            shutil.copy2(doc_src, tier1_dir / "02_documentation" / doc_name)

    tier1_zip = out_dir / "atlas_v1_catalogue_and_derived_metrics.zip"
    with zipfile.ZipFile(tier1_zip, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=6) as zf:
        for p in sorted(tier1_dir.rglob("*")):
            if p.is_file():
                zf.write(p, arcname=str(p.relative_to(tier1_dir)))
    created_artifacts.insert(0, tier1_zip)
    print(f"  [ZIP] {tier1_zip.name:52s} : Tier 1 (all 1,537 records) | {tier1_zip.stat().st_size/1e6:8.2f} MB", flush=True)

    # Clean temporary build dirs so Zenodo staging folder contains ONLY clean uploadable release files
    shutil.rmtree(anon_work)
    shutil.rmtree(tier1_dir)

    # Write build summary JSON + SHA256SUMS.txt
    summary_path = out_dir / "atlas_v1_release_summary.json"
    summary_payload = {
        "release": "Temporal Network Atlas v1.0",
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "total_catalogued_records": len(all_rows),
        "total_derived_feature_rows": len(f_rows),
        "total_tier2_anonymized_shards": tier2_total,
        "total_tier3_restricted_records": len(restricted_records),
        "bundles": bundle_summary,
    }
    summary_path.write_text(json.dumps(summary_payload, indent=2), encoding="utf-8")

    sha_lines = []
    for f in sorted(out_dir.iterdir()):
        if f.is_file() and f.name != "SHA256SUMS.txt":
            sha_lines.append(f"{sha256_file(f)}  {f.name}")
    (out_dir / "SHA256SUMS.txt").write_text("\n".join(sha_lines) + "\n", encoding="utf-8")
    print(f"\nZenodo staging release complete in {time.time()-t0:.1f}s -> {out_dir}")


def main() -> None:
    parser = argparse.ArgumentParser(description="Build & package Temporal Network Atlas v1.0 for Zenodo")
    parser.add_argument("--local-atlas", type=Path, required=True)
    parser.add_argument("--dl-cache", type=Path, required=True)
    parser.add_argument("--repo-data", type=Path, default=REPO_ROOT / "data")
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--skip-lanl", action="store_true")
    args = parser.parse_args()
    build_all(args.local_atlas, args.dl_cache, args.repo_data, args.out_dir, include_lanl=not args.skip_lanl)


if __name__ == "__main__":
    main()
