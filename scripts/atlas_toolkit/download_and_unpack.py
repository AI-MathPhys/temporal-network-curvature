#!/usr/bin/env python3
"""Verify, unpack, and inspect Temporal Network Atlas v1.0 Zenodo release archives.

Usage:
    # Verify SHA-256 checksums of downloaded Zenodo files
    python download_and_unpack.py --zenodo-dir /path/to/downloaded_zenodo --verify

    # Unpack Tier 1 + all commercially permissive Tier 2 bundles into ./atlas_data
    python download_and_unpack.py --zenodo-dir /path/to/downloaded_zenodo --unpack ./atlas_data --only-permissive

    # Include segregated Non-Commercial SocioPatterns bundle (academic research only)
    python download_and_unpack.py --zenodo-dir /path/to/downloaded_zenodo --unpack ./atlas_data --include-noncommercial

    # Look up upstream download & reconstruction instructions for any Tier-3 dataset
    python download_and_unpack.py --zenodo-dir /path/to/downloaded_zenodo --lookup konect:edit-enwiki
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
import zipfile
from pathlib import Path


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(4 << 20):
            h.update(chunk)
    return h.hexdigest()


def verify_checksums(zdir: Path) -> None:
    sums = zdir / "SHA256SUMS.txt"
    if not sums.exists():
        raise FileNotFoundError(f"SHA256SUMS.txt not found in {zdir}")
    checked = 0
    for line in sums.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        expected, fname = line.split(None, 1)
        fp = zdir / fname.strip()
        if not fp.exists():
            print(f"  [MISSING - skipped] {fname}")
            continue
        got = sha256_file(fp)
        if got != expected:
            raise RuntimeError(f"SHA-256 MISMATCH for {fname}: got {got}, expected {expected}")
        print(f"  [OK] {fname}")
        checked += 1
    print(f"Verified {checked} files against SHA256SUMS.txt.")


def unpack_bundles(zdir: Path, out_dir: Path, only_permissive: bool, include_nc: bool, include_lanl: bool) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    tier1 = zdir / "atlas_v1_catalogue_and_derived_metrics.zip"
    if tier1.exists():
        print(f"Extracting Tier 1 -> {out_dir}")
        with zipfile.ZipFile(tier1, "r") as zf:
            zf.extractall(out_dir)

    bundles = [
        ("atlas_v1_shards_cc0_public_domain.zip", True),
        ("atlas_v1_shards_cc_by_4.zip", True),
        ("atlas_v1_shards_cc_by_sa_4.zip", True),
        ("atlas_v1_shards_odbl_1.zip", True),
    ]
    if include_lanl:
        bundles.append(("atlas_v1_shards_cc0_lanl_cyber1.zip", True))
    if include_nc and not only_permissive:
        bundles.append(("atlas_v1_shards_cc_by_nc_sa_3_noncommercial.zip", False))

    extracted_shards = 0
    for bname, _ in bundles:
        bp = zdir / bname
        if not bp.exists():
            print(f"  [NOT PRESENT] {bname} (download from Zenodo if needed)")
            continue
        b_meta_dir = out_dir / "bundle_licenses" / bp.stem
        b_meta_dir.mkdir(parents=True, exist_ok=True)
        print(f"Extracting {bname} -> {out_dir}")
        with zipfile.ZipFile(bp, "r") as zf:
            for member in zf.namelist():
                if member in ("LICENSE.txt", "ATTRIBUTION.md", "MANIFEST.json"):
                    (b_meta_dir / member).write_bytes(zf.read(member))
                elif member.startswith("shards/") and member.endswith(".npz"):
                    zf.extract(member, out_dir)
                    extracted_shards += 1
    print(f"Done! Extracted {extracted_shards} anonymized Tier-2 shards into {out_dir / 'shards'}.")


def lookup_dataset(zdir: Path, query: str) -> None:
    rm = zdir / "atlas_v1_restricted_datasets_manifest.json"
    if not rm.exists():
        raise FileNotFoundError(f"{rm} not found")
    data = json.loads(rm.read_text(encoding="utf-8"))
    q = query.lower()
    hits = [r for r in data["records"] if q in r["dataset_id"].lower() or q in r.get("repository", "").lower()]
    print(f"Found {len(hits)} matching Tier-3 records (showing up to 10):")
    for r in hits[:10]:
        print(f"\n  dataset_id   : {r['dataset_id']}")
        print(f"  repository   : {r['repository']} ({r['domain']})")
        print(f"  license_spdx : {r['license_spdx']} ({r['exclusion_reason']})")
        print(f"  upstream_url : {r['upstream_url']} | DOI: {r['doi']}")
        print(f"  instructions : {r['acquisition_instructions']}")


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify, unpack, and query Temporal Network Atlas v1.0")
    parser.add_argument("--zenodo-dir", type=Path, required=True, help="Directory containing downloaded Zenodo Atlas v1.0 files")
    parser.add_argument("--verify", action="store_true", help="Verify SHA256SUMS.txt")
    parser.add_argument("--unpack", type=Path, default=None, help="Extract Tier 1 + Tier 2 shards into this directory")
    parser.add_argument("--only-permissive", action="store_true", help="Skip Non-Commercial (CC BY-NC-SA) bundle")
    parser.add_argument("--include-noncommercial", action="store_true", help="Also unpack Non-Commercial SocioPatterns bundle (academic use only)")
    parser.add_argument("--include-lanl", action="store_true", help="Also unpack optional 4.7 GB LANL Cyber1 shard")
    parser.add_argument("--lookup", type=str, default=None, help="Look up acquisition instructions for a Tier-3 dataset ID or repository")
    args = parser.parse_args()

    if args.verify:
        verify_checksums(args.zenodo_dir)
    if args.unpack is not None:
        unpack_bundles(args.zenodo_dir, args.unpack, args.only_permissive, args.include_noncommercial, args.include_lanl)
    if args.lookup:
        lookup_dataset(args.zenodo_dir, args.lookup)
    if not (args.verify or args.unpack or args.lookup):
        parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
