# Twelve event files in the Temporal Network Atlas

**Release reviewed on 19 December 2026** · [Zenodo v1.0](https://doi.org/10.5281/zenodo.25033850) · [Original twelve flags](https://github.com/Aurelien-Pelissier/tn-atlas-latex/blob/091b8a02e0ec1083202212fede59c3af4f2ee282/supplementary_data_1/LICENSING_AUDIT_REPORT.md)

**Correct the public notices before the next distribution.** Six SocioPatterns source entries identify CC0, while the Atlas assigns them a noncommercial share-alike licence. EuPPollNet has a confirmed CC BY 4.0 grant and incomplete source credit in the distributed bundle. Two other SocioPatterns licence versions and the IVS redistribution basis still need confirmation. The USGS and NUWiNS reviews support keeping those files in the permissive bundle.

No provider statement examined expressly rules out all redistribution of any of these twelve files. The review does not establish compliance with private agreements or make a finding of infringement. The [registry](licences_and_permissions.csv) still flags ten files for action, including seven where the issue is how the terms or credit are presented. A separate check found three malformed arrays.

## Evidence and release actions

The [hash inventory](evidence/twelve_checks.json) records each selected event file, its upstream label, the manifest digest for its content and the digests of the nine notices examined. All twelve published files matched their SHA-256 values in their respective manifests. The audit read the licence text, attribution table and manifest from each of the three relevant archives. Matching a manifest tests file identity and integrity. It cannot establish rights.

### Six CC0 sources in the noncommercial bundle

Every source asset listed for these six records matched the catalogue SHA-256. All six provider entries point to [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/). The v1 noncommercial archive instead assigns BY-NC-SA 3.0 to each source in its manifest and attribution table. Its licence text also bars commercial users from downloading the whole archive.

Correct the six source declarations. In a new release, segregate CC0 inputs from noncommercial material, document any separate rights in Atlas contributions and retain the study credits below. A bundle-level policy cannot change the original providers’ dedications. Previously published links to the original data remain useful. Three of the files need a data correction before reissue.

| Provider entry | Events in v1 | Credit requested by provider | Action |
|---|---:|---|---|
| [Co-location across several deployments](https://sociopatterns.org/datasets/co-location-data-for-several-sociopatterns-data-sets/) | 28,452,583 | [Génois and Barrat, 2018](https://doi.org/10.1140/epjds/s13688-018-0140-1) | Relabel. Preserve its composite status outside event accounting. |
| [Workplace, first deployment](https://sociopatterns.org/datasets/contacts-in-a-workplace/) | 9,827 | [Génois et al., 2015](https://doi.org/10.1017/nws.2015.10) | Relabel and repair the array. |
| [Workplace, second deployment](https://sociopatterns.org/datasets/test/) | 78,249 | [Génois and Barrat, 2018](https://doi.org/10.1140/epjds/s13688-018-0140-1) | Relabel and repair. The source identifier ends in “test”. |
| [SFHH conference](https://sociopatterns.org/datasets/sfhh-conference-data-set/) | 70,261 | [Génois and Barrat, 2018](https://doi.org/10.1140/epjds/s13688-018-0140-1) | Relabel and repair the array. |
| [Kenyan households](https://sociopatterns.org/datasets/kenyan-households-contact-network/) | 32,643 | [Kiti et al., 2016](https://doi.org/10.1140/epjds/s13688-016-0084-2) | Relabel and retain study credit. |
| [South African households](https://sociopatterns.org/datasets/south-african-households-contact-networks/) | 140,542 | [Kleynhans et al., 2023](https://doi.org/10.7554/eLife.84753) | Relabel the matched [data asset](https://github.com/crdm-nicd/sashts/tree/7b43d0ceebc66b4fe879ff6aa314e9d725ca4bd1). Keep separate terms for any software. |

### Two SocioPatterns sources with no stated version

Both providers state BY-NC-SA and request specific paper citations. The current entries supply no version number or version-specific licence link. All three source assets match. The Atlas specifies 3.0 and lists generic dataset titles with the SocioPatterns name. The two requested studies are absent from those attribution rows.

| Entry | Events | Add to the credit line |
|---|---:|---|
| [Baboon interactions](https://sociopatterns.org/datasets/baboons-interactions/) | 63,095 | SocioPatterns and [Gelardi et al., Proceedings of the Royal Society A 476, 20190737 (2020)](https://doi.org/10.1098/rspa.2019.0737). Identify the proximity-sensor stream. |
| [Rural Malawi contacts](https://sociopatterns.org/datasets/contact-patterns-in-a-village-in-rural-malawi/) | 102,293 | SocioPatterns and [Ozella et al., EPJ Data Science 10, 46 (2021)](https://doi.org/10.1140/epjds/s13688-021-00302-w). |

Look for a versioned licence retained with the original download. Otherwise ask SocioPatterns to confirm the applicable legal instrument and the treatment of converted arrays. Until confirmed, provide source links in place of these two files in any new event distribution. Preserve attribution, source links, licence notices, a description of changes and any applicable share-alike conditions. Do not extend the restriction to the other six sources.

The archive equates noncommercial use with academic-only use and categorically excludes commercial users. [Creative Commons guidance](https://wiki.creativecommons.org/wiki/NonCommercial_interpretation) focuses on the purpose of the use. Neither an employer nor an academic affiliation decides it on its own. Document the independent research purpose and keep commercial applications out of scope absent separate authorization. The [3.0 legal code](https://creativecommons.org/licenses/by-nc-sa/3.0/legalcode.en) is the instrument claimed by the archive. Its applicability to these two deposits remains unconfirmed.

### Four other providers

**EuPPollNet · 147,494 events · Correct the credit.** The catalogue's 89,555,660-byte input matches the SHA-256 of [Zenodo v1.3.0, DOI 10.5281/zenodo.15183272](https://doi.org/10.5281/zenodo.15183272). This resolves the prior version uncertainty. The CC BY 4.0 bundle includes the licence link and a general modification statement, but only credits the database name and points to a secondary listing. Add all five deposit creators and a direct DOI in the manifest and notice. Retain other supplied notices and check any separately credited third-party contributions. [Section 3(a) of CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode.en) allows context-appropriate credit, so the incomplete inline listing alone does not establish a violation.

Suggested replacement credit

> Jose B. Lanuza, Tiffany Knight, Nerea Montes-Perez, Will Glenny and Ignasi Bartomeus. *EuPPollNet*, v1.3.0. [Zenodo](https://doi.org/10.5281/zenodo.15183272), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Temporal Network Atlas converted the data to its event format, removed external node identifiers, reassigned node indices and shifted the time origin. See the [associated paper](https://doi.org/10.1111/geb.70000).

**IVS observing sessions · 228 events · Confirm the redistribution basis.** The [2025 session index](https://ivscc.gsfc.nasa.gov/sessions/2025/) is at NASA GSFC. The [IVS terms of reference](https://ivscc.gsfc.nasa.gov/about/org/documents/ivsTOR.html) describe public access and coordination across participating organizations. This does not establish that every contribution is a US federal work. The [US Copyright Office](https://www.copyright.gov/circs/circ14.pdf) distinguishes underlying facts from creative selection and arrangement. The table was derived from factual station membership and session times. The release nevertheless makes an unsupported blanket public-domain assertion. Remove that assertion and link to the session index until IVS confirms the basis for sharing the derived compilation. Follow the [IVS credit guidance](https://ivscc.gsfc.nasa.gov/publications/citation.html), including [Nothnagel et al., 2017](https://doi.org/10.1007/s00190-016-0950-5). The current index differs from the frozen snapshot. The 229 page inputs were not reconstructed.

**USGS GCCEL · 39,779 events · Keep with better provenance.** The [USGS release page](https://www.usgs.gov/data/global-catalog-calibrated-earthquake-locations) explicitly marks [DOI 10.5066/P95R8K8G](https://doi.org/10.5066/P95R8K8G) CC0. Cite Harley M. Benz, *Global Catalog of Calibrated Earthquake Locations*, USGS, 2021. Use the specific CC0 basis for covered data in place of the generic government-work rationale. The original six inputs were not all matched to current files. Keep the snapshot information and review any independently sourced additions separately.

**NUWiNS mobile measurements · 11,529 events · Keep with provenance.** The [project description](https://github.com/NUWiNS/pam2025-multi-carrier-dataset/tree/782b712599f3710f7d3acff57097af6ca14660ae) expressly presents a dataset and scripts. The [root CC0 dedication](https://github.com/NUWiNS/pam2025-multi-carrier-dataset/blob/782b712599f3710f7d3acff57097af6ca14660ae/LICENSE) predates the data commits. All 5,053 distinct Git LFS object hashes matched the 5,055 distinct hashes in the 5,069-entry input list. Two distinct inputs remain unmatched. This is strong evidence for the contributors’ own data, subject to third-party rights. Retain the pinned licence, record the two unmatched inputs and cite [Chen et al., PAM 2025](https://doi.org/10.1007/978-3-031-85960-1_19).

## Separate data integrity finding

The [source convention](https://sociopatterns.org/datasets/co-location-data-for-several-sociopatterns-data-sets/) is time, participant, participant. For each file below, using the **third** column as time instead reproduced both the sorted timestamp frequencies and the sorted participant incidence frequencies of the actual Zenodo array. Using the first column as time reproduced neither. Reassigning node labels and shifting the time origin cannot explain the count differences.

| Event file | Source participants | Published nodes | Source times | Published times |
|---|---:|---:|---:|---:|
| Workplace 2013 | 92 | 7,188 | 7,104 | 88 |
| Workplace 2015 | 217 | 18,699 | 18,488 | 211 |
| SFHH | 403 | 3,906 | 3,509 | 398 |

Warn users against using these three arrays for analysis. Rebuild them with explicit time-first parsing. Check aggregate counts, time spans, sorted incidence frequencies and time multiplicities against the matched inputs, then regenerate dependent statistics and checksums. Check other files using the same importer before declaring the correction complete. Do not reconstruct participant identities.

These three direct-contact records contribute zero to the nonredundant event count. Their family primaries, clock records and Figure 1 observations are separate co-presence records from Network Repository. The checks rule out direct inclusion of the malformed files in the 381 observations. They do not rule out effects on ancillary analyses or other processing paths. No scientific analysis was rerun.

## Release checklist

1. Add an immediate advisory to the existing release description. Identify the six source-label differences, the three files to avoid and the attribution corrections. Clarify that the record-level noncommercial tag is not a licence for each constituent file.
2. Check retained agreements and request the two confirmations below. Keep the relevant event files out of a new bundle until their terms are documented.
3. Prepare a corrected version with aligned licence files, contributor credits, per-file manifests, checksums, catalogue labels and release-generation rules. Preserve the historical DOI and the provenance of prior results. Verify the corrected bundles against the new manifests before release.

Suggested SocioPatterns enquiry

> Which version of CC BY-NC-SA applies to the baboon proximity and rural Malawi contact datasets? We would like to redistribute converted event arrays for noncommercial research, with reassigned node indices and relative timestamps. Could you confirm the applicable licence link, share-alike terms and preferred credits?

Suggested IVS enquiry

> We derived a table of 228 observing sessions in 2025 from published session times and participating station lists. May we redistribute a transformed version of this table alongside research code and metadata? Which licence, attribution and any additional conditions should accompany the file?

This review records the original [Zenodo release](https://zenodo.org/records/25033850). No provider was contacted and no existing public file was changed.
