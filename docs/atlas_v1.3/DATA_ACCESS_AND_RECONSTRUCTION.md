# Access and reconstruction

Start with [event coverage](EVENT_COVERAGE.csv) and the [file-specific terms](DATA_LICENSES.md). For the 310 records in the [redistribution audit](REDISTRIBUTION_AUDIT.csv), filter by `disposition`.

* **included** gives an event table. Check [projection credits](PROJECTION_CREDITS.csv) and read the indicated Parquet member under its terms. Keep clock caveats with the data.
* **verified_alias** gives an exact undirected temporal equivalent up to node renaming and clock origin. Obtain the named original archive in this release and use read_view.py. No additional provider access is necessary.
* **provider_only** requires separately obtained input files. The audit records why, what would resolve the uncertainty, and how to identify the source version. Provider access may require an agreement, registration, or a request to the curators. Some original links no longer respond.

Extract the [offline reconstruction kit](reconstruction.zip). Run `python rebuild.py list` and `python rebuild.py show RECORD_ID` to locate the recipe. Use its README for setup and examples, inputs.csv for file sizes and SHA-256, verification.csv for test status, and evidence.csv for checked references. The offline build accepts only exact input files, stages them in a private directory, runs that record’s importer and checks the historical output. It does not contact providers or require secrets in the command line. No script grants access or guarantees that a provider still offers a particular snapshot.

The kit validates the raw reconstruction before writing `corrected.npz` for the five sources that require clock processing. Use `corrected.npz` for analysis. The original checks are independently recorded for all 310 recipes. Random public labels are not reproduced. Consult the individual provider terms and retain all source credits.

## Reading the archives


1. Verify downloaded files against SHA256SUMS.txt. The toolkit includes download_and_unpack.py. Extract into a clean directory and preserve the licence folders.
2. For public arrays, use 00_catalogue/streams.csv. Each stream_id matches dataset_id inside the file and in the feature table. Each catalogue_id matches the catalogue's dataset_id. The two high-school paths also appear separated by a vertical bar in the parent record. Where an individual file digest is blank in the stream index, consult the original archive manifest.
3. For additional event projections, use EVENT_COVERAGE.csv and ADDITIONAL_CREDITS.csv. For records without projections, consult atlas_v1_restricted_datasets_manifest.json. Obtain the data from the provider under its access conditions. A metadata-only record may lack any event file. Check the catalogue's raw_sha256 list against the files used. The numbers in IMPORT_AUDIT.csv refer to the selected event lists, excluding side tables and auxiliary files.
4. For the nine repaired contacts, read each whitespace-delimited proximity row as time in seconds, participant i and participant j. Preserve repeated contacts. Ignore class and occupation columns. Exclude diaries, friendship networks, metadata and summary files. Keep distinct daily layers on the exhibition clock. Process high school 2011 and 2012 independently.
5. For SNAP MOOC, use mooc_actions.tsv only. Select USERID, TARGETID and TIMESTAMP. Prefix user identifiers with user: and targets with activity: before assigning integer indices. Keep the user-to-activity direction. Each action is one event.
6. Sort stably by time, subtract the earliest timestamp per stream and retain unit weights. Compare the event and node counts with the [import audit](IMPORT_AUDIT.csv). Relative indices in the public arrays are permuted. Do not attempt to recover identities.

The standalone toolkit is for inspecting and analysing prepared arrays. Recomputing paper benchmarks requires a separately validated cohort and fitted reference tables.

## Additional sources and trajectories

Consult data/atlas_expansion/sources.csv and Supplementary Data 1 sheets 06, 08 and 10 for source-specific evidence and attribution. The archive `atlas_v1_expansion.zip` contains aggregate results. Additional event files are deposited separately. Provider terms remain applicable. The code licence covers only the software. Access to the original upstream records may require separate approval. The computational procedure is in experiments/atlas_expansion/README.md.

The companion atlas_v1_trajectories.zip contains no source arrays. Consult its SOURCES.md and atlas_registry.csv and workbook sheet 16. Credit the original creators. Data from The OpenSky Network, https://www.opensky-network.org, June 2022 flight list, https://doi.org/10.5281/zenodo.6797232. The flight-list terms include supplying OpenSky a link to the publication. No flight identifiers, tracks or reconstructed legs are distributed. The PRC sample is a separately released selection.



## Time units and observation limits

The deposited projections and `corrected.npz` already use the analysis clocks. **Do not rescale them.** The conversion instructions below apply only to the raw reconstruction from the specified provider files.

| Source | Verified issue | How to use it |
|---|---|---|
| rescan:mangal-repository | 14,146 missing dates were cast to integers, creating an artificial origin. Stored units also had a scale error. | Use the 131,843 dated rows in the deposited table. The time column is measured in seconds from the first dated interaction. |
| rescan:globi-repository | The event dates use microseconds. The unconverted converter divided by one billion. All 14,727,918 dated rows were checked. | Multiply unconverted time by 1000 to obtain seconds. Calendar precision varies across studies. |
| nyctlc:trip-records | Same unit problem on both pickup and dropoff. The September partition includes outlying dates and 45 negative durations. | Multiply unconverted time and duration by 1000 for seconds. Check the outliers and report any further exclusions. |
| citibike:trip-histories | Microseconds used with a nanosecond divisor. The original trips include 317 negative intervals. | Multiply unconverted time and end by 1000. Audit durations before use. |
| rescan:zenodo-bluesky-v3 | Minute-resolution source times were converted through microseconds. | Multiply the numeric elapsed clock by 1000 for seconds. This record is distinct from the Blue Start study. |
| rescan:somar-blue-start | A single observation is separated from the next by 1,718,323,200 seconds in the frozen series. | Check the extreme gap before interpreting the span or long-run rates. No row was removed. |

Mangal has 145,989 interactions. The elapsed-time inventory uses the 131,843 with dates. The Global Fishing Watch 2024 exposure window is 31,622,400 seconds long. Its first and last observed start times differ by 31,622,399 seconds.

See the [analysis workflow](../../experiments/atlas_corrections/) for treatment of self-contacts, sampling and the paired clock checks.
