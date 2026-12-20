# Access and reconstruction

1. Verify downloaded files against SHA256SUMS.txt. The toolkit includes download_and_unpack.py. Extract into a clean directory and preserve the licence folders.
2. For public arrays, use 00_catalogue/streams.csv. Each stream_id matches dataset_id inside the file and in the feature table. Each catalogue_id matches the catalogue's dataset_id. The two high-school paths also appear separated by a vertical bar in the parent record. Where an individual file digest is blank in the stream index, consult the original archive manifest.
3. For other records, consult atlas_v1_restricted_datasets_manifest.json. Obtain the data from the provider under its access conditions. A metadata-only record may lack any event file. Check the catalogue's raw_sha256 list against the files used. The numbers in IMPORT_AUDIT.csv refer to the selected event lists, excluding side tables and auxiliary files.
4. For the nine repaired contacts, read each whitespace-delimited proximity row as time in seconds, participant i and participant j. Preserve repeated contacts. Ignore class and occupation columns. Exclude diaries, friendship networks, metadata and summary files. Keep distinct daily layers on the exhibition clock. Process high school 2011 and 2012 independently.
5. For SNAP MOOC, use mooc_actions.tsv only. Select USERID, TARGETID and TIMESTAMP. Prefix user identifiers with user: and targets with activity: before assigning integer indices. Keep the user-to-activity direction. Each action is one event.
6. Sort stably by time, subtract the earliest timestamp per stream and retain unit weights. Compare event counts, node counts and unique times with CORRECTIONS.md. Relative indices in the public arrays are permuted. Do not attempt to recover identities.

The standalone toolkit is for inspecting and analysing prepared arrays. Recomputing paper benchmarks requires a separately validated cohort and fitted reference tables.

## Expansion annex

Consult data/atlas_expansion/sources.csv and Supplementary Data 1 sheets 06, 08 and 10 for source-specific evidence and attribution. The analysis archive has no new event-level payloads. Provider terms remain applicable. The code licence covers only the software. Access to the original upstream records may require separate approval. The computational procedure is in experiments/atlas_expansion/README.md.

The companion atlas_v1_trajectories.zip contains no source arrays. Consult its SOURCES.md and atlas_registry.csv and workbook sheet 16. Credit the original creators. Data from The OpenSky Network, https://www.opensky-network.org, June 2022 flight list, https://doi.org/10.5281/zenodo.6797232. The flight-list terms include supplying OpenSky a link to the publication. No flight identifiers, tracks or reconstructed legs are distributed. The PRC sample is a separately released selection.
