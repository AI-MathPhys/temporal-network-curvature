# Licensing audit · 19 December 2026

**Review before public release.** The [Zenodo v1 release](https://zenodo.org/records/25033850) contains 136 event files across six archives. All paths match the public catalogue. 10 records warrant follow-up before reuse. No file with a confirmed prohibition on sharing harmonized events was found among these 136. That check cannot establish legal clearance.

| Category | Records | Families | Characterized networks |
|---|---:|---:|---:|
| All entries | 1,541 | 289 | 381 |
| Verified explicit declaration or agreement | 150 | 63 | 42 |
| Provider agreement or custom terms reported | 32 | 19 | 16 |
| Raw redistribution permitted | 72 | 35 | 25 |
| Raw redistribution conditional | 73 | 26 | 17 |
| Raw redistribution prohibited | 4 | 2 | 0 |
| Raw redistribution unclear | 1,392 | 241 | 339 |
| Licence or scope unresolved | 1,391 | 240 | 339 |
| Attribution required | 190 | 72 | 80 |
| Noncommercial condition | 10 | 8 | 3 |
| Registration or institutional approval identified | 11 | 4 | 1 |
| Data use agreement identified | 5 | 3 | 0 |
| Present in public event bundles | 136 | 57 | 45 |
| Public catalogue without bundled events | 1,401 | 244 | 336 |
| Public catalogue with recorded feature counts | 1,371 | 176 | 381 |
| External, outside v1 catalogue | 4 | 4 | 0 |
| Difference from release label | 8 | 7 | 2 |
| Event bundle review required | 10 | 9 | 6 |

Records are counted once per row. A family counts if any member matches. Mixed families can appear under several permissions, and the composite contributes to no family. Network counts use only the exact Figure 1 record. A verified declaration establishes the terms found, not ownership or permission for every application. Unknowns are not counted as negative findings. Custom terms include historical review classifications, which still require confirmation. The metadata-only count describes release contents, with no blanket conclusion about reuse rights.

## Event bundles requiring review

| Record | v1 label | Follow-up | Evidence |
|---|---|---|---|
| ivs:vlbi-2025 | USGov-PD | IVS permits public access. Confirm redistribution of the derived session table and remove the unsupported blanket US government designation. | [Provider](https://ivscc.gsfc.nasa.gov/about/org/documents/ivsTOR.html) |
| rescan:euppollnet | CC-BY-4.0 | Source SHA-256 matches v1.3.0. Retain the licence and change notice, add the five dataset creators and replace the indirect reference with the version DOI. | [Provider](https://zenodo.org/records/15183272) |
| sociopatterns:baboons-interactions | CC-BY-NC-SA-3.0 | Source checksums match. Confirm which BY-NC-SA version governs the data. Add the requested study citation and remove the unsupported academic-only restriction. | [Provider](https://sociopatterns.org/datasets#dataset-baboons-interactions) |
| sociopatterns:co-location-data-for-several-sociopatterns-data-sets | CC-BY-NC-SA-3.0 | Source checksums match the CC0 entry. Separate this file from the noncommercial bundle and preserve the requested study credit. | [Provider](https://sociopatterns.org/datasets#dataset-co-location-data-for-several-sociopatterns-data-sets) |
| sociopatterns:contact-patterns-in-a-village-in-rural-malawi | CC-BY-NC-SA-3.0 | Source checksums match. Confirm which BY-NC-SA version governs the data. Add the requested study citation and remove the unsupported academic-only restriction. | [Provider](https://sociopatterns.org/datasets#dataset-contact-patterns-in-a-village-in-rural-malawi) |
| sociopatterns:contacts-in-a-workplace | CC-BY-NC-SA-3.0 | Source checksums match the CC0 entry. Separate this file from the noncommercial bundle and preserve the requested study credit. Withhold the transformed file until timestamp and node columns have been corrected. | [Provider](https://sociopatterns.org/datasets#dataset-contacts-in-a-workplace) |
| sociopatterns:kenyan-households-contact-network | CC-BY-NC-SA-3.0 | Source checksums match the CC0 entry. Separate this file from the noncommercial bundle and preserve the requested study credit. | [Provider](https://sociopatterns.org/datasets#dataset-kenyan-households-contact-network) |
| sociopatterns:sfhh-conference-data-set | CC-BY-NC-SA-3.0 | Source checksums match the CC0 entry. Separate this file from the noncommercial bundle and preserve the requested study credit. Withhold the transformed file until timestamp and node columns have been corrected. | [Provider](https://sociopatterns.org/datasets#dataset-sfhh-conference-data-set) |
| sociopatterns:south-african-households-contact-networks | CC-BY-NC-SA-3.0 | Source checksums match the CC0 entry. Separate this file from the noncommercial bundle and preserve the requested study credit. | [Provider](https://sociopatterns.org/datasets#dataset-south-african-households-contact-networks) |
| sociopatterns:test | CC-BY-NC-SA-3.0 | Source checksums match the CC0 entry. Separate this file from the noncommercial bundle and preserve the requested study credit. Withhold the transformed file until timestamp and node columns have been corrected. | [Provider](https://sociopatterns.org/datasets#dataset-test) |

The [detailed review of all twelve original flags](TWELVE_SOURCE_REVIEW.md) found six CC0 sources under an overbroad noncommercial label, two unversioned noncommercial grants, one credit correction and one outstanding IVS question. NUWiNS and USGS have supporting CC0 evidence. A flag can indicate a notice correction even when sharing is allowed. Three transformed files also need a separate data repair.

## Other differences outside the event bundles

| Record | v1 label | Follow-up | Evidence |
|---|---|---|---|
| physionet:mimic-iv-fhir-demo | PhysioNet-Credentialed-Health-Data-1.5.0 | Open FHIR demo. The release groups this record with credentialed data. | [Provider](https://physionet.org/content/mimic-iv-fhir-demo/view-license/2.1.0/) |
| physionet:inspire-1.4.2-perioperative-events | PhysioNet-Credentialed-Health-Data-1.5.0 | Credentialed access only. Follow the data use agreement and review any aggregate release for disclosure risk. | [Provider](https://physionet.org/content/inspire/view-license/1.4.2/) |

## Archive checks

| Bundle key | Matched event files |
|---|---:|
| cc0_lanl_cyber1 | 1 |
| cc0_public_domain | 57 |
| cc_by_4 | 53 |
| cc_by_nc_sa_3_noncommercial | 14 |
| cc_by_sa_4 | 1 |
| odbl_1 | 10 |

The six ZIP directory listings contain the expected licence, attribution and manifest entries. The versioned catalogue ZIP was checked against its published checksum. Its decompressed catalogue matches the source used here. The restricted manifest covers exactly the other 1,401 resource entries. The additional review inspected notices in three bundles and verified all twelve flagged members against manifest hashes. See the [evidence](evidence/README.md). The other 124 payloads, private agreements and historical changes to provider terms remain outside this check.

## Unresolved cases

The full queue is in [the permissions table](licences_and_permissions.csv). Filter verification_status to values other than Verified, then review conflicting_license_information and distribution_decision separately. The large KONECT and Network Repository groups require upstream study-level checks. A repository citation alone cannot identify the rights holder. Figshare returned empty licence fields for the two checked deposits. Original author names, institution-specific approvals, access credentials and redistribution rights in derived tables remain unverified wherever the registry is blank or unclear. No public event, spectrum or spreading-result package was created.
