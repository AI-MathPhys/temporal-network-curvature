# Evidence snapshots

The release inventory records Zenodo version 25033850 on 19 December 2026. Each list comes from the ZIP central directory, read via HTTP range requests. The declared archive checksums come from the Zenodo API. Only the catalogue ZIP was fully downloaded and checksum-tested. A directory match establishes presence by name, not event content, authorisation or completeness of notices. The catalogue digest covers the decompressed CSV. No event files are included.

The provider decisions in rights.py reflect a dated manual review of original pages, DOI metadata and repository APIs. Changing them requires new evidence. The source labels remain visible alongside the review. Short licence identifiers are transcribed where possible. Longer descriptions are paraphrased. Follow the linked original terms before reuse.

## Detailed review of twelve original flags

[twelve_checks.json](twelve_checks.json) lists the published paths, manifest SHA-256 values, counts and original licence labels for the twelve entries in the [initial queue](https://github.com/Aurelien-Pelissier/tn-atlas-latex/blob/091b8a02e0ec1083202212fede59c3af4f2ee282/supplementary_data_1/LICENSING_AUDIT_REPORT.md). The three bundles were accessed via byte ranges. Each of the nine notice files was read and hashed. Each selected NPZ was read in memory, checked against its manifest SHA-256 and inspected for array dimensions with pickle loading disabled. This verifies consistency with the release, independently of upstream rights. No event files are included.

For all eight SocioPatterns records and EuPPollNet, matched_input_sha256 contains the exact raw source hashes checked against the original catalogue. For NUWiNS, unique Git LFS SHA-256 object IDs from the pinned GitHub tree were compared with the catalogue hash set. Only the publisher declaration and DOI were verified for USGS. The IVS page is mutable. The [detailed review](../TWELVE_SOURCE_REVIEW.md) documents the limits of the comparison and the additional aggregate tests of three contact files. Public URLs and provider declarations can change, so the generator uses these dated decisions without making network requests.
