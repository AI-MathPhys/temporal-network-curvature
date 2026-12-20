> **Historical v1.0 document.** For the corrected Atlas, use the [v1.1 guidance](atlas_v1.1/ANONYMIZATION_POLICY.md), [corrections](atlas_v1.1/CORRECTIONS.md) and [credits](atlas_v1.1/SOURCE_CREDITS.csv). The original release remains available for comparison.

# Anonymization & Privacy Sanitization Policy — Temporal Network Atlas v1.0

To protect individual privacy across human, clinical, educational, communication, financial, and cybersecurity temporal networks, **Temporal Network Atlas v1.0** enforces strict, automated, programmatically verified anonymization across all published files:

## 1. Zero Personal Identifiers in Tier-2 Event Shards (`src/temporal_curvature/anonymize.py`)

Every redistributed `.npz` shard in Tier 2 (`136` license-cleared shards) is transformed before packaging as follows:

1. **Complete Removal of External Node Identifiers (`node_external_id`):**
   The `node_external_id` array is replaced with an empty Unicode array (`shape=(0,)`). No usernames, email addresses, IP addresses, hostnames, student IDs, wallet/entity addresses, customer IDs, phone numbers, vessel MMSIs, or real-world station/person names are retained.
2. **Cryptographic Bijective Node-Index Permutation:**
   Active node indices (`src`, `dst`, `event_nodes`) are mapped bijectively onto `0 .. N-1` via a deterministic per-shard permutation seeded by `SHA-256("tna-v1.0-node-perm:" + dataset_id)`. This preserves exact graph/hypergraph isomorphism, bipartiteness, degree sequences, multiplicity spectra, and spreading dynamics while severing correspondence with original sequential source IDs.
3. **Relative Time-Origin Normalization (`t0 = 0.0`) & Wall-Clock Scrubbing:**
   Event timestamps `time` (and finite interval `end` times) are shifted so that `min(time) == 0.0`. Absolute calendar/Unix fields (`time_origin`, `time_origin_unix`) are stripped from `metadata_json` so event trains cannot be joined back against external wall-clock records.
4. **Strict Metadata Allowlisting:**
   `metadata_json` retains only an explicit allowlist of non-identifying scientific schema and citation fields (`dataset_id`, `title`, `repository`, `domain`, `subdomain`, `directed`, `bipartite`, `event_class`, `event_encoding`, `time_unit`, `n_events`, `n_nodes`, `license_spdx`, `doi`, `source_page`, `citation`, `anonymized: true`). Local build paths (`raw_paths`, `archive_member`, `feature_sample_path`), raw `readme_excerpt` text, and any string matching an email or filesystem pattern are stripped.
5. **Automated Post-Write Verification (`verify_anonymized_shard`):**
   Every single written `.npz` shard is automatically verified to satisfy:
   - `len(node_external_id) == 0`;
   - zero email regex matches, zero local filesystem tokens (`/home/`, `/Users/`, `/usr/local`, `C:\`, `raw_paths`), and zero `time_origin` tokens in `metadata_json`;
   - exact invariance of `n_events`, `n_nodes`, relative `time` arrays (`atol <= 1e-9`), and mean positive node inter-event time $\mu$ (`rtol <= 1e-8`) relative to the pre-anonymization shard.

## 2. Tier-1 Derived Atlas & Public Live Streams

- **Derived catalogue & feature tables (`atlas_v1_catalogue_public.csv`, `atlas_v1_features_public.csv`, `115+` benchmark tables):** Contain exclusively dataset-level, colony-level, session-level, or aggregate statistical descriptors. All internal/local path columns (`raw_paths`, `shard_path`, `tail_extreme_sidecar`) are dropped prior to export.
- **Credentialed clinical records (PhysioNet MIMIC-IV / MIMIC-IV-ED / eICU-CRD / INSPIRE / CEKG):** Strictly excluded from all event-level exports. Zero patient-level, admission-level, or timestamped clinical rows exist anywhere in this release or in the GitHub repository.
- **Prospective public streams (Ethereum/Polygon/Base, Bluesky, Wikimedia, BGP):** User/wallet identifiers were hashed or discarded in memory during acquisition; only aggregate token-hour, block-level, and stratum-level statistics are stored. Any `0x...` hex strings in `prospective_multiday_replication.csv` or `diurnal_24h_anchor_and_status.json` are solely public ERC-20 smart-contract token addresses (e.g., USDC, WETH) and public block hashes, never personal user addresses.

## 3. Ethical Use & Anti-Re-Identification Commitment

Users downloading Temporal Network Atlas v1.0 agree not to attempt to re-identify individual human subjects, patients, students, or private users from any anonymized event shard or derived table.
