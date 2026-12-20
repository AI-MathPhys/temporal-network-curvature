# Access and reconstruction for v1.3

Start with EVENT_COVERAGE.csv. For the 310 reviewed contributors, filter REDISTRIBUTION_AUDIT.csv on disposition.

* **included** gives a new event table. Check V1_2_CREDITS.csv and read the indicated Parquet member under its terms. Keep clock caveats with the data.
* **verified_alias** gives an exact undirected temporal equivalent up to node renaming and clock origin. Obtain the named original archive in this release and use read_view.py. No additional provider access is necessary.
* **provider_only** requires separately obtained input files. The audit records why, what would resolve the uncertainty, and how to identify the source version. Provider access may require an agreement, registration, or a request to the curators. Some original links no longer respond.

Extract atlas_v12_reconstruction.zip. Run python rebuild.py list and python rebuild.py show RECORD_ID to locate the recipe. Use its README for setup and examples, inputs.csv for file sizes and SHA-256, verification.csv for test status, and evidence.csv for checked references. The offline build accepts only exact input files, stages them in a private directory, runs that record’s importer and checks the historical output. It does not contact providers or require secrets in the command line. No script grants access or guarantees that a provider still offers a particular snapshot.

The kit checks the original clock first and then writes a separate corrected.npz for each of the five revised sources. Use the latter in the analysis. The original checks are independently recorded for all 310 recipes. Random public labels are not reproduced. Consult the individual provider terms and retain all source credits.

## Inherited file layouts


1. Verify downloaded files against SHA256SUMS.txt. The toolkit includes download_and_unpack.py. Extract into a clean directory and preserve the licence folders.
2. For public arrays, use 00_catalogue/streams.csv. Each stream_id matches dataset_id inside the file and in the feature table. Each catalogue_id matches the catalogue's dataset_id. The two high-school paths also appear separated by a vertical bar in the parent record. Where an individual file digest is blank in the stream index, consult the original archive manifest.
3. For new event projections, use EVENT_COVERAGE.csv and ADDITIONAL_CREDITS.csv. For records without projections, consult atlas_v1_restricted_datasets_manifest.json. Obtain the data from the provider under its access conditions. A metadata-only record may lack any event file. Check the catalogue's raw_sha256 list against the files used. The numbers in IMPORT_AUDIT.csv refer to the selected event lists, excluding side tables and auxiliary files.
4. For the nine repaired contacts, read each whitespace-delimited proximity row as time in seconds, participant i and participant j. Preserve repeated contacts. Ignore class and occupation columns. Exclude diaries, friendship networks, metadata and summary files. Keep distinct daily layers on the exhibition clock. Process high school 2011 and 2012 independently.
5. For SNAP MOOC, use mooc_actions.tsv only. Select USERID, TARGETID and TIMESTAMP. Prefix user identifiers with user: and targets with activity: before assigning integer indices. Keep the user-to-activity direction. Each action is one event.
6. Sort stably by time, subtract the earliest timestamp per stream and retain unit weights. Compare event counts, node counts and unique times with CORRECTIONS.md. Relative indices in the public arrays are permuted. Do not attempt to recover identities.

The standalone toolkit is for inspecting and analysing prepared arrays. Recomputing paper benchmarks requires a separately validated cohort and fitted reference tables.

## Expansion annex

Consult data/atlas_expansion/sources.csv and Supplementary Data 1 sheets 06, 08 and 10 for source-specific evidence and attribution. The original atlas_v1_expansion.zip contains aggregate results. Additional event files are deposited separately. Provider terms remain applicable. The code licence covers only the software. Access to the original upstream records may require separate approval. The computational procedure is in experiments/atlas_expansion/README.md.

The companion atlas_v1_trajectories.zip contains no source arrays. Consult its SOURCES.md and atlas_registry.csv and workbook sheet 16. Credit the original creators. Data from The OpenSky Network, https://www.opensky-network.org, June 2022 flight list, https://doi.org/10.5281/zenodo.6797232. The flight-list terms include supplying OpenSky a link to the publication. No flight identifiers, tracks or reconstructed legs are distributed. The PRC sample is a separately released selection.


## Expanded deposit

Read RELEASE_INDEX.md for the current scope. The original event ZIP manifests apply to their own contents. Check ADDITIONAL_CREDITS.csv for the file, original title and creators, provider link, source terms and changes for every additional event table. Keep attribution and notices when extracting or redistributing files. Provider terms also apply to underlying source data used to regenerate these analyses.

* atlas_v1_google.parquet, atlas_v1_ctu_iot23.parquet, both Solana files and the 103 small arrays in atlas_v1_event_guide.zip are CC BY 4.0 projections. See https://creativecommons.org/licenses/by/4.0/ and the credits CSV. Changes include relative clocks, local indexing and omission of original identifiers and auxiliary attributes.
* atlas_v1_public_outputs.zip contains eight TGB files under MIT, CC0 or CC BY 4.0 as specified per entry. See the enclosed MIT notice and CREDITS.csv.
* **Noncommercial only** — atlas_v1_events_additional.zip (six TGB projections) and atlas_v1_noncommercial_travel.zip (BPI Travel Permit). The latter uses https://creativecommons.org/licenses/by-nc/4.0/. TGB identifies thgl-forum as CC BY-NC 2.0 and thgl-myket as CC BY-NC 4.0. For the four other projections the benchmark authors state CC BY-NC without specifying the version. Retain this designation and consult the provider before downstream redistribution. See https://tgb.complexdatalab.com/docs/linkprop/ and https://tgb.complexdatalab.com/docs/nodeprop/. The original noncommercial SocioPatterns file retains its own separate ShareAlike obligation.
* Credit Huang et al. and the original dataset creators for TGB. See https://tgb.complexdatalab.com/docs/thg/ and https://tgb.complexdatalab.com/docs/tkg/ for further dataset-specific notices.
* Atlas-authored descriptors, UMAP tables, experimental measurements and documentation are CC BY 4.0. The project code is MIT under its included notice. Retain the source repository licences and study credits. The paper and external material retain their original rights. The archive grants no broader permission to extract or distribute provider data, video, third-party inputs or identifying information.

See atlas_v1_processing.zip for offline checks, source digest matching and importer code. Use the inventory keys in EVENT_COVERAGE.csv to link the current projections. It can take several provider requests to rebuild a restricted study.
