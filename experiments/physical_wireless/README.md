# FIT IoT-LAB Physical Wireless Programme (Live Grenoble M3 Hardware + Pre-Deployment Emulator)

Implements the RIOT OS 2022.07 IEEE 802.15.4 firmware (`firmware/`), live Grenoble M3 hardware orchestration (`run_live_iotlab_hardware.py`), hardware OML energy & statistical analysis (`analyze_hardware.py`), link-matrix characterization (`characterize_links.py`), pre-execution SHA-256 schedule & prediction freezing (`predict.py`), deployment wrapper (`deploy.py`), pre-deployment simulator (`run_experiment.py`), OML log ingestion (`collect_logs.py`), and paired statistical analysis (`analyze.py`).

## Live Physical FIT IoT-LAB Grenoble M3 Hardware Results (`results_hardware/`)

Executed remotely on physical **IoT-LAB M3 boards** (STM32F103REY + AT86RF231 IEEE 802.15.4 radios, unmodified RIOT `gnrc_netif` CSMA-CA + hardware auto-ACK, isolated channel 26, PAN `0xCAFE`, OML power monitoring profile `curvature_energy` at 8,244 µs × 4 averaging):

- **Live Experiment A (`EXP_ID=463400`, 17 RF-verified Grenoble M3 boards, 108/108 trials at 100% transmitter participation, 17/17 OML coverage, `98.54 mW/node` idle):**
  - Uniformly staggering identical periodic clocks raises delivery over synchronized traffic by **+24.14 pp** across all 36 matched strata (`36/36` positive, Wilcoxon $P = 1.68\times 10^{-7}$) and measured energy efficiency by **+14.64 deliveries/J** (`+43.0%`, $P = 1.08\times 10^{-8}$).
  - At $n=16$ below single-sink saturation ($T=100, 250$ ms): `40.9%` / `43.4%` synchronized $\to$ **`100.0%`** staggered (`0.0%` L2 failure), lifting energy efficiency **2.52×** (`96.0` vs. `38.1` deliv/J) and **2.26×** (`38.2` vs. `16.9` deliv/J).
- **Live Experiment B1 (`EXP_ID=463396–463399`, 4 spatially disjoint ~18 m Grenoble corridor wings = 64 distinct M3 boards, 120/120 held-out runs, 24,000 confirmed transmissions, 16/16 OML coverage, `99.6–100.3 mW/node` idle):**
  - Frozen pre-execution predictions (`hw_exp_b_topo{0..3}_frozen_lock.json`, SHA-256 verified): **$r = 0.9999$**, MAE $= 0.017$ unique deliveries/msg, $99.5\%$ pairwise sign accuracy across 20 `(wing, policy)` cells.
  - At strictly matched hardware energy (`9.84–9.85 J`/run), `curvature_guided` reaches **`18.26` unique deliveries/J** vs. `persistent` (`3.99`/J, `+357.7%`, $P = 1.19\times 10^{-7}$), `uniform_random` (`12.40`/J, `+47.2%`, $P = 1.19\times 10^{-7}$), `round_robin` (`17.83`/J, `+2.42%`, $P = 2.26\times 10^{-6}$), and calibrated `strength_round_robin` (`18.20`/J, $P = 0.345$).
- **Live Experiment B2 — Follow-Up 1: Physical Co-Channel Burst Interference (`EXP_ID=463402–463404`, 3 disjoint ~20 m wings = 60 M3 boards [16 protocol + 4 CSMA-CA burst interferers per wing], 120 runs, 16/16 OML coverage, `102.7–105.1 mW/node` idle):**
  - Shifts `77.7%` (`251/323`) of active links into the transitional `[0.10, 0.85]` zone and induces real CSMA-CA burst departure from independent attempts (`slope = 0.651`, $r = 0.943$, `88.6%` sign acc.; SHA-256 locks `hw_exp_b2_topo{0..2}_frozen_lock.json`).
  - `curvature_guided` (`5.42` deliv/J) widens its margin over `round_robin` (`4.45`/J) to **+21.7%** ($P = 1.27\times 10^{-4}$), beats `uniform_random` by **+30.7%** ($P = 9.08\times 10^{-5}$) and `persistent` by **+155.3%** ($P = 1.19\times 10^{-7}$), and raises per-transmitted-frame hardware L2 ACK efficiency by **+21.9%** over calibrated `strength_round_robin` (`23/24` blocks, $P = 8.34\times 10^{-7}$).
- **Live Experiment B3 — Follow-Up 2: Physical 2-Hop Multi-Hop Forwarding (`EXP_ID=463408–463410`, 3 disjoint ~30 m corridors = 48 M3 boards, 90 runs, $B_1 = 3$, 32,603 live over-the-air hop-2 RX frames, 16/16 OML coverage, `102.8–103.4 mW/node` idle):**
  - Exact two-hop curvature allocation (`curvature_2hop`) deliberately trades minor hop-1 reach (`2.06` vs. `2.16` `curvature_1hop` / `2.20` `round_robin`) to activate mid-corridor bridge relays, increasing strictly hop-2-only reach to **`6.81`** vs. `5.90` (`curvature_1hop`, **+15.4%**, $P = 0.0365$), `5.97` (`round_robin`, **+14.1%**, $P = 0.0428$), and `5.22` (`persistent`, **+30.6%**, $P = 1.48\times 10^{-3}$).
  - Real 2-hop energy efficiency reaches **`9.96` deliv/J** (`+35.6%` vs. persistent, $P = 1.45\times 10^{-4}$; `+15.3%` vs. uniform random, $P = 0.0385$; `+10.1%` vs. 1-hop curvature; `+8.5%` vs. round robin), with frozen analytical 2-hop predictions achieving $r = 0.894$ and `92.4%` sign accuracy (`hw_exp_b3_topo{0..2}_frozen_lock.json`).

### Re-running on FIT IoT-LAB Grenoble

```bash
# 1. Cross-compile RIOT OS 2022.07 firmware on grenoble.iot-lab.info
source /opt/riot.source
BOARD=iotlab-m3 RIOTBASE=~/RIOT make -C ~/curvature_fw -j4 all

# 2. Create OML power-monitoring profile (once per account)
iotlab-profile addm3 -n curvature_energy -voltage -current -power -period 8244 -avg 4

# 3. Execute live Experiments A & B1 + Follow-Ups B2 (burst) & B3 (2-hop)
python3 -u ~/run_live_iotlab_hardware.py --stage both --n-topos 4 --out-dir ~/curvature_live_results_final
python3 -u ~/run_live_iotlab_followups.py --stage both --n-topos 3 --out-dir ~/curvature_live_followups

# 4. Analyze pulled hardware artifacts locally
python -m experiments.physical_wireless.analyze_hardware --hw-dir experiments/physical_wireless/results_hardware
```

## Pre-Deployment Burst-Channel Sensitivity Emulator (`results/`)

```bash
python -m experiments.physical_wireless.characterize_links
python -m experiments.physical_wireless.predict
python -m experiments.physical_wireless.run_experiment --mode predeploy_sim
python -m experiments.physical_wireless.analyze
```
