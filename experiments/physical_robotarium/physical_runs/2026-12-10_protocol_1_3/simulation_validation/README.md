# Local simulator evidence only

This archive contains both stage CSV tables, frozen calibration plan and predictions, aggregate report, audit report, all 120 per-run JSON reports and stdout logs, and all 120 exported summary JSON files. `reports/` repeats the 40 held-out reports referenced by the physical batch. The figure is `arrival_calibration.png`.

The 120 raw NPZ trajectories total about 312 MiB and are retained locally, not included in this Git folder. Their original SHA-256 hashes are in `trace_manifest.json`. The recorded trajectory audit was performed against those files; reproducing that audit requires the trajectories or fresh simulator runs. This is therefore a summary/report archive, not a complete raw-trajectory archive.

Original report paths use the Windows-relative prefix `calibration_v1_3\`; within this archive, remove that prefix and normalize backslashes to slashes to locate the corresponding report. Original files and hashes have not been rewritten. Source code is preserved byte-for-byte under `validation_source/`.

To reproduce fresh simulator runs on Windows with Python 3.12.10, copy `validation_source/` into a new scratch directory, install `requirements-validation.txt`, and run `python calibrate_v1_3.py`, followed by `python audit_v1_3.py`. The calibration runner writes a new `calibration_v1_3/` directory and refuses to overwrite frozen artifacts. `python -m pytest test_submission.py` runs the regression checks. These commands run only the local simulator; they do not submit to Robotarium. Fresh wall times, timestamps and regenerated report hashes will differ.

`engineering_checks/` records the prior initialization stress check and regression-test result. The historical simulator manifests and reports are evidence of completed local work, not physical submission status; see `../physical_status.json` for that status.
