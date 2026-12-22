# Data terms and attribution

The data have source-specific rights. Atlas-authored documentation and descriptions are CC BY 4.0. Original project code uses MIT under the included notice. Neither grant overrides source data licences, access agreements, obligations to cite, or privacy rights.

For each projection, retain the exact credit, change notice, links and terms in [projection credits](PROJECTION_CREDITS.csv) and its archive. Consult the [redistribution audit](REDISTRIBUTION_AUDIT.csv) for the source-level rationale. This evidence-based assessment is limited to the listed event projections and versions. Uncertainty is recorded as a reason for withholding. It does not establish that every withheld file is prohibited. Recheck terms before downstream use.

| Archive | Conditions |
|---|---|
| atlas_v12_attributed_events.zip | CC BY 4.0 except the CC0 UNSW-IoTraffic flow projection. Keep the IMOS acknowledgements and requested citations. |
| atlas_v12_additional_attribution.zip | TGS and Blue Start are CC BY 4.0. Observe the Blue Start no-reidentification condition in its study description. Retain the original author citations. |
| atlas_v12_sharealike_events.zip | The [Network Repository policy](https://networkrepository.com/policy.php) expressly allows redistribution and transformation under attribution and ShareAlike. Preserve the original credits, notices and same terms. No edition is specified on the policy page and no edition was assigned here. Clarify the edition with the repository before combining this material under a specific version. |
| atlas_v12_noncommercial_events.zip | SAP SALT is CC BY-NC-SA 4.0 and the Utah study is CC BY-NC 3.0 Unported. Distribute separately under each applicable licence. |
| atlas_v12_public_source_events.zip | Illinois bee data are CC0. Retain GDELT attribution and its required website link. Identify the TLC public source, partition and changes. See the notices in the package. |
| atlas_v12_biotic_events.zip | GloBI’s interpreted data product lists CC0. The indexed Mangal product lists CC BY 4.0. Credit the original studies using the enclosed source tables. Neither notice gives blanket rights over separately obtained original inputs. |

The eight equivalent views retain their original SocioPatterns terms. The six co-location layers are CC0. Infectious and Hypertext are CC BY-NC-SA 3.0. Refer to SOURCE_CREDITS.csv and mirror_views.csv. The reconstruction scripts supply no licence for provider-side material. Earlier licence worksheets and access indexes describe earlier packages. The current root files supersede them for these 310 decisions.

## Source archives


The Atlas is a collection with several licences. A catalogue licence does not grant permission to redistribute any upstream dataset. Keep the source attribution, supplied notices, modification history and applicable terms with reused files.

| File or archive suffix | Coverage | Terms |
|---|---:|---|
| Catalogue, Atlas-authored descriptors and documentation | 1,537 catalogue entries | Aurélien Pélissier (2026), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for Atlas contributions |
| cc0_public_domain | 62 files | [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/) or [PDDL 1.0](https://opendatacommons.org/licenses/pddl/1-0/) per manifest |
| cc0_lanl_cyber1 | 1 file | [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/) |
| cc_by_4 | 53 files | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) |
| cc_by_sa_4 | 1 file | [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) |
| odbl_1 | 10 files | [ODbL 1.0](https://opendatacommons.org/licenses/odbl/1-0/) |
| cc_by_nc_sa_3_noncommercial | 7 files, 6 records | [CC BY-NC-SA 3.0 Unported](https://creativecommons.org/licenses/by-nc-sa/3.0/) |
| Toolkit | Code | MIT, see the enclosed notice |

## Source attribution

[The source credit table](SOURCE_CREDITS.csv) records the changes, source links and credit lines. It supplements the manifest of each event archive. Each processed event file uses the Atlas schema with external identifiers removed, indices permuted and times shifted. The [import audit](IMPORT_AUDIT.csv) and [access guide](DATA_ACCESS_AND_RECONSTRUCTION.md) describe the contact lists and school-year split. Please acknowledge the [SocioPatterns collaboration](https://www.sociopatterns.org/) and cite the indicated studies, including both primary-school papers. The 2013 high-school page contains a malformed hyperlink whose encoded target identifies BY-NC-SA 3.0. The workplace identifier ending in test is the second deployment.

The segregated BY-NC-SA files may be used for noncommercial purposes under the linked terms. Comply with the attribution and ShareAlike requirements for redistribution and adaptations. The CC0 dedications for the other six SocioPatterns records are separate. Privacy and other applicable rights may still apply.

Credit Jose B. Lanuza, Tiffany Knight, Nerea Montes-Perez, Will Glenny and Ignasi Bartomeus for [EuPPollNet v1.3.0](https://doi.org/10.5281/zenodo.15183272), CC BY 4.0. Retain separately supplied notices. See the [associated paper](https://doi.org/10.1111/geb.70000).

## Event files withheld

The [baboon](https://sociopatterns.org/datasets/baboons-interactions/) and [Malawi](https://sociopatterns.org/datasets/contact-patterns-in-a-village-in-rural-malawi/) pages specify BY-NC-SA without a version. The [IVS session index](https://ivscc.gsfc.nasa.gov/sessions/2025/) does not resolve redistribution rights for contributed material. NOASSERTION marks these open questions. Ask the respective provider before redistributing. The omission is precautionary and makes no finding of infringement.

## Other sources

Consult data/atlas_expansion/sources.csv and Supplementary Data 1 sheets 06, 08 and 10 for source-specific evidence and attribution. The original atlas_v1_expansion.zip contains aggregate results. Additional event files are deposited separately. Provider terms remain applicable. The code licence covers only the software. Access to the original upstream records may require separate approval. The computational procedure is in experiments/atlas_expansion/README.md.

The companion atlas_v1_trajectories.zip contains no source arrays. Consult its SOURCES.md and atlas_registry.csv and workbook sheet 16. Credit the original creators. Data from The OpenSky Network, https://www.opensky-network.org, June 2022 flight list, https://doi.org/10.5281/zenodo.6797232. The flight-list terms include supplying OpenSky a link to the publication. No flight identifiers, tracks or reconstructed legs are distributed. The PRC sample is a separately released selection.


## Additional deposits

See the [inventory guide](README.md) for coverage. The original event ZIP manifests apply to their own contents. Check [additional credits](ADDITIONAL_CREDITS.csv) for the file, original title and creators, provider link, source terms and changes for every additional event table. Keep attribution and notices when extracting or redistributing files. Provider terms also apply to underlying source data used to regenerate these analyses.

* atlas_v1_google.parquet, atlas_v1_ctu_iot23.parquet, both Solana files and the 103 small arrays in atlas_v1_event_guide.zip are CC BY 4.0 projections. See https://creativecommons.org/licenses/by/4.0/ and the credits CSV. Changes include relative clocks, local indexing and omission of original identifiers and auxiliary attributes.
* atlas_v1_public_outputs.zip contains eight TGB files under MIT, CC0 or CC BY 4.0 as specified per entry. See the enclosed MIT notice and CREDITS.csv.
* **Noncommercial only** — atlas_v1_events_additional.zip (six TGB projections) and atlas_v1_noncommercial_travel.zip (BPI Travel Permit). The latter uses https://creativecommons.org/licenses/by-nc/4.0/. TGB identifies thgl-forum as CC BY-NC 2.0 and thgl-myket as CC BY-NC 4.0. For the four other projections the benchmark authors state CC BY-NC without specifying the version. Retain this designation and consult the provider before downstream redistribution. See https://tgb.complexdatalab.com/docs/linkprop/ and https://tgb.complexdatalab.com/docs/nodeprop/. The original noncommercial SocioPatterns file retains its own separate ShareAlike obligation.
* Credit Huang et al. and the original dataset creators for TGB. See https://tgb.complexdatalab.com/docs/thg/ and https://tgb.complexdatalab.com/docs/tkg/ for further dataset-specific notices.
* Atlas-authored descriptors, UMAP tables, experimental measurements and documentation are CC BY 4.0. The project code is MIT under its included notice. Retain the source repository licences and study credits. The paper and external material retain their original rights. The archive grants no broader permission to extract or distribute provider data, video, third-party inputs or identifying information.

See atlas_v1_processing.zip for offline checks, source digest matching and importer code. Use the inventory keys in EVENT_COVERAGE.csv to link the current projections. It can take several provider requests to rebuild a restricted study.
