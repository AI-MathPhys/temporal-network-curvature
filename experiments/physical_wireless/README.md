# FIT IoT-LAB Physical Wireless Programme

Implements the RIOT OS firmware (`firmware/`), link-matrix characterization (`characterize_links.py`),
pre-execution schedule & prediction freezing (`predict.py`), deployment wrapper (`deploy.py`),
execution harness (`run_experiment.py`), OML power & serial log ingestion (`collect_logs.py`),
and paired statistical analysis (`analyze.py`) for IEEE 802.15.4 M3 wireless networks (AT86RF231).

## Pre-Deployment Validation (Local IEEE 802.15.4 CSMA-CA + AT86RF231 Power Emulator)

```bash
python -m experiments.physical_wireless.characterize_links
python -m experiments.physical_wireless.predict
python -m experiments.physical_wireless.run_experiment --mode predeploy_sim
python -m experiments.physical_wireless.analyze
```

## Executing on Physical FIT IoT-LAB Grenoble M3 Hardware

1. Register at https://www.iot-lab.info, upload `~/.ssh/id_ed25519.pub`, and authenticate on `grenoble.iot-lab.info` via `iotlab-auth -u YOUR_LOGIN`.
2. Cross-compile `firmware/` on the Grenoble frontend with `source /opt/riot.source && BOARD=iotlab-m3 make -C firmware all`.
3. Run `iot-lab-radio` characterization on reserved M3 boards and pass the CSV to `characterize_links.py --hardware-csv ...`, then freeze predictions via `predict.py`.
4. Submit the energy-monitored reservation via `deploy.py --login YOUR_LOGIN --firmware curvature.elf` and ingest `~/.iot-lab/EXP_ID/consumption/` + `serial_aggregator` logs with `collect_logs.py`.
