#!/usr/bin/env python3
"""License-audited data discovery, inspection, and retrieval utility.

Raw third-party empirical datasets are NOT bundled inside this MIT repository.
This utility lets users:
  1. Inspect all 136 upstream archives, license tiers, and redistribution status.
  2. Download verified permissive upstream datasets (or companion Zenodo Atlas
     v1.0 multi-license bundles once published) with explicit ``--accept-licenses``.
  3. Export ``TNC_ATLAS_DIR`` and ``TNC_STROEYMEYT_DIR`` shell variables.

Examples:
    python -m experiments.fetch_data --list
    python -m experiments.fetch_data --licenses
    python -m experiments.fetch_data --restricted-summary
    python -m experiments.fetch_data --zenodo-record --only-permissive --skip-lanl --accept-licenses
    python -m experiments.fetch_data --env
"""
from __future__ import annotations

import argparse
import collections
import csv
import hashlib
import json
import sys
import urllib.request
from pathlib import Path

from temporal_curvature.paths import get_paths

DEFAULT_ZENODO_ATLAS_RECORD = "25033849"
DEFAULT_ZENODO_ATLAS_DOI = "10.5281/zenodo.25033849"

DIRECT_UPSTREAM_SOURCES = {
    "temporal_network_atlas_v1": {
        "name": "Temporal Network Atlas (catalogue, event projections, analyses and toolkit)",
        "host": "Zenodo",
        "doi": DEFAULT_ZENODO_ATLAS_DOI,
        "url": f"https://doi.org/{DEFAULT_ZENODO_ATLAS_DOI}",
        "license": "Multi-license (MIT / CC-BY-4.0 / CC0 / ODbL / NC-SA)",
        "permissive": True,
        "size_approx": "~11.2 GB for the full v1.1 release",
        "note": "Use --zenodo-record --only-permissive --skip-lanl --accept-licenses to skip the designated noncommercial and LANL bundles. Check the terms for each source.",
    },
    "stroeymeyt2018": {
        "name": "Stroeymeyt et al. (2018) Ant Colony Pathogen Transmission (Science)",
        "host": "Zenodo",
        "doi": "10.5281/zenodo.1480665",
        "url": "https://zenodo.org/records/1480665",
        "license": "CC-BY-4.0",
        "permissive": True,
        "size_approx": "24.7 GB (full tracking archive); 528 KB derived worker table bundled in data/",
        "note": "Use Zenodo record 1480665 to re-extract raw 0.5 fps tracking; colony & worker qPCR tables are already in data/.",
    },
    "sociopatterns_epidemiology": {
        "name": "SocioPatterns Wearable Proximity Networks (Primary/High School, Hospital, Workplace, Conference, Malawi)",
        "host": "SocioPatterns / Zenodo Atlas NonCommercial bundle",
        "doi": "10.1371/journal.pone.0023176",
        "url": "http://www.sociopatterns.org/datasets/",
        "license": "CC-BY-NC-SA-3.0",
        "permissive": False,
        "size_approx": "~18 MB (14 anonymized shards)",
        "note": "NonCommercial-ShareAlike; segregated in atlas_v1_shards_cc_by_nc_sa_3_noncommercial.zip.",
    },
    "ibl_neuropixels": {
        "name": "International Brain Laboratory Brain-Wide Neuropixels Map (21 sessions)",
        "host": "IBL Open Data Portal (ONE-api / AWS S3)",
        "doi": "10.1038/s41586-025-09235-0",
        "url": "https://data.internationalbrainlab.org/",
        "license": "CC-BY-4.0",
        "permissive": True,
        "size_approx": "Streamed per session via ONE-api",
        "note": "21-session coarsening & ISI-shuffle summary tables are bundled in data/neural_*.csv.",
    },
    "physionet_clinical": {
        "name": "PhysioNet MIMIC-IV v3.1 / MIMIC-IV-ED v2.2 / eICU-CRD v2.0 / INSPIRE / CEKG",
        "host": "PhysioNet (Credentialed Health Data Access)",
        "doi": "10.13026/kpb9-mt58",
        "url": "https://physionet.org/content/mimiciv/3.1/",
        "license": "PhysioNet-Credentialed-Health-Data-1.5.0",
        "permissive": False,
        "size_approx": "Credentialed DUA required; NEVER redistributed",
        "note": "Requires CITI training and signed PhysioNet DUA. Only aggregate metadata/coarse metrics appear in Tier 1.",
    },
}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def cmd_list() -> None:
    p = get_paths()
    cat_pub = p.data_dir / "atlas_v1_catalogue_public.csv"
    print("=== Direct Key Benchmarks ===")
    for k, info in DIRECT_UPSTREAM_SOURCES.items():
        tag = "PERMISSIVE" if info["permissive"] else "RESTRICTED/NC"
        print(f"  {k:28s} | {info['license']:38s} | {tag:13s} | {info['url']}")

    if cat_pub.exists():
        csv.field_size_limit(sys.maxsize)
        with open(cat_pub, encoding="utf-8", errors="replace") as f:
            rows = list(csv.DictReader(f))
        tiers = collections.Counter(r.get("redistribution_tier", "") for r in rows)
        lics = collections.Counter(r.get("license_spdx", "") for r in rows)
        print(f"\n=== Temporal Network Atlas v1.0 Catalogue ({len(rows)} records) ===")
        for tier, cnt in tiers.most_common():
            print(f"  {tier:35s}: {cnt:5d} records")
        print("\nTop license classifications:")
        for lic, cnt in lics.most_common(15):
            print(f"  {lic:35s}: {cnt:5d} records")
    else:
        print(f"\n(Catalogue {cat_pub} not found; run scripts/build_zenodo_atlas.py or download Tier 1 ZIP.)")


def cmd_licenses() -> None:
    p = get_paths()
    doc = p.repo_root / "docs" / "DATA_LICENSES.md"
    if not doc.exists():
        doc = p.repo_root / "DATA_LICENSES.md"
    if doc.exists():
        print(doc.read_text(encoding="utf-8"))
    else:
        cmd_list()


def cmd_restricted_summary() -> None:
    p = get_paths()
    rm_path = p.data_dir / "atlas_v1_restricted_datasets_manifest.json"
    if not rm_path.exists():
        print(f"Restricted manifest not found at {rm_path}")
        return
    data = json.loads(rm_path.read_text(encoding="utf-8"))
    print(f"Restricted / non-redistributed manifest: {data.get('total_excluded_records', 0)} records")
    for cat, cnt in sorted(data.get("counts_by_exclusion_reason", {}).items(), key=lambda kv: -kv[1]):
        print(f"  {cat:40s}: {cnt:5d}")
    print("\nTop excluded repositories (all retain Tier 1 derived coarse metrics in data/):")
    for rep, cnt in sorted(data.get("counts_by_repository", {}).items(), key=lambda kv: -kv[1])[:20]:
        print(f"  {rep:45s}: {cnt:5d}")


def cmd_download_zenodo(record_id: str, only_permissive: bool, skip_lanl: bool, accept_licenses: bool) -> None:
    if not accept_licenses:
        print(
            "REFUSED: You must explicitly pass --accept-licenses after reviewing DATA_LICENSES.md.",
            file=sys.stderr,
        )
        raise SystemExit(2)
    p = get_paths()
    out_dir = p.atlas_dir / "zenodo_downloads"
    out_dir.mkdir(parents=True, exist_ok=True)
    api_url = f"https://zenodo.org/api/records/{record_id}"
    if record_id == DEFAULT_ZENODO_ATLAS_RECORD:
        api_url += "/versions/latest"
    req = urllib.request.Request(api_url, headers={"User-Agent": "temporal-network-curvature/1.0"})
    with urllib.request.urlopen(req, timeout=30) as resp:
        meta = json.loads(resp.read().decode("utf-8"))
    files = meta.get("files", [])
    print(f"Zenodo record {meta.get('id', record_id)}: {len(files)} files")
    for finfo in files:
        key = finfo["key"]
        if only_permissive and ("noncommercial" in key.lower() or "nc_sa" in key.lower() or key == "atlas_v1_events_additional.zip"):
            print(f"  [SKIP non-commercial] {key}")
            continue
        if skip_lanl and "lanl_cyber1" in key.lower():
            print(f"  [SKIP optional 4.7 GB LANL] {key}")
            continue
        link = finfo["links"]["self"]
        dst = out_dir / key
        print(f"  [FETCH] {key} ({finfo.get('size', 0)/1e6:.2f} MB) -> {dst}")
        urllib.request.urlretrieve(link, dst)
        print(f"    SHA-256: {sha256_file(dst)}")


def cmd_env() -> None:
    p = get_paths()
    print(f'export TNC_REPO_ROOT="{p.repo_root}"')
    print(f'export TNC_DATA_DIR="{p.data_dir}"')
    print(f'export TNC_ATLAS_DIR="{p.atlas_dir}"')
    print(f'export TNC_STROEYMEYT_DIR="{p.stroeymeyt_dir}"')
    print(f'export TNC_WORK_DIR="{p.work_dir}"')


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Temporal Network Atlas license inspector and fetcher")
    parser.add_argument("--list", action="store_true", help="List datasets and Tier 1/2/3 counts")
    parser.add_argument("--licenses", action="store_true", help="Print DATA_LICENSES.md")
    parser.add_argument("--restricted-summary", action="store_true", help="Summarize excluded/restricted datasets")
    parser.add_argument("--zenodo-record", type=str, nargs="?", const=DEFAULT_ZENODO_ATLAS_RECORD, help="Fetch the latest Atlas release via the permanent DOI, or specify a version record ID")
    parser.add_argument("--only-permissive", action="store_true", help="Skip designated noncommercial bundles. Check source terms before reuse.")
    parser.add_argument("--skip-lanl", action="store_true", help="Skip optional 4.7 GB LANL Cyber1 bundle")
    parser.add_argument("--accept-licenses", action="store_true", help="Acknowledge upstream dataset licenses before downloading")
    parser.add_argument("--env", action="store_true", help="Print shell export lines for TNC_* paths")
    args = parser.parse_args(argv)

    if args.env:
        cmd_env()
        return 0
    if args.licenses:
        cmd_licenses()
        return 0
    if args.restricted_summary:
        cmd_restricted_summary()
        return 0
    if args.zenodo_record:
        cmd_download_zenodo(args.zenodo_record, args.only_permissive, args.skip_lanl, args.accept_licenses)
        return 0
    cmd_list()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
