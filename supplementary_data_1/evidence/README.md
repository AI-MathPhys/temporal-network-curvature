# Evidence snapshots

The source audit records archive membership as observed on 19 December 2026. See [event coverage](../../docs/atlas_v1.3/EVENT_COVERAGE.csv) for the complete inventory. Each list comes from the ZIP central directory, read via HTTP range requests. The declared archive checksums come from the Zenodo API. Only the catalogue ZIP was fully downloaded and checksum-tested. A directory match establishes presence by name, not event content, authorisation or completeness of notices. The catalogue digest covers the decompressed CSV. No event files are included.

The provider decisions in rights.py reflect a dated manual review of original pages, DOI metadata and repository APIs. Changing them requires new evidence. The source labels remain visible alongside the review. Short licence identifiers are transcribed where possible. Longer descriptions are paraphrased. Follow the linked original terms before reuse.

## Verification of twelve source records

[twelve_checks.json](twelve_checks.json) lists the published paths, manifest SHA-256 values, counts and original licence labels for the twelve entries selected for detailed review. The three bundles were accessed via byte ranges. Each of the nine notice files was read and hashed. Each selected NPZ was read in memory, checked against its manifest SHA-256 and inspected for array dimensions with pickle loading disabled. This verifies consistency with the release, independently of upstream rights. No event files are included.

For all eight SocioPatterns records and EuPPollNet, matched_input_sha256 contains the exact raw source hashes checked against the original catalogue. For NUWiNS, unique Git LFS SHA-256 object IDs from the pinned GitHub tree were compared with the catalogue hash set. Only the publisher declaration and DOI were verified for USGS. The IVS page is mutable. The [import checks](../../docs/atlas_v1.3/IMPORT_AUDIT.csv) summarize the tests for the contact files. Public URLs and provider declarations can change, so the generator uses these dated decisions without making network requests.
