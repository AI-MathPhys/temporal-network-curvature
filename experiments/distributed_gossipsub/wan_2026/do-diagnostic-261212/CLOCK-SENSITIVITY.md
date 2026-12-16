# How much clock accuracy does this pilot need?

The original 1 ms gate failed. The 14 chrony readings bracketing seven diagnostics gave combined clock uncertainty estimates of 6.36–7.16 ms. These are estimates of possible error, not observed offsets between the VMs. The [chrony tracking guide](https://chrony-project.org/doc/4.6/chronyc.html) describes the per-host calculation. The pilot summed the two host bounds. Endpoint samples do not prove a continuous bound.

## Conditional replay of the 140 ms deadline

For each cross-site delivery with measured elapsed time d and assumed pairwise error B, count it in the lower estimate if d + B ≤ 140 ms and in the upper estimate if d − B ≤ 140 ms. For same-VM deliveries use the local monotonic duration. Count missing deliveries as failures. Each 32-peer run has 800 × 31 = 24,800 possible deliveries. These conservative ranges describe timestamp uncertainty for the observed events. They do not quantify run-to-run variation or simulate what would have happened if the clocks had changed.

| 32 peers, capacity 2 per 50 ms | ±6 ms | ±8 ms | ±10 ms |
|---|---:|---:|---:|
| Staggered | 99.98% | 99.98% | 99.98% |
| Random periodic | 69.61–70.27% | 69.58–70.27% | 69.30–70.27% |
| Bursty | 62.84–63.33% | 62.75–63.45% | 62.69–63.50% |
| Synchronized | 28.68–29.46% | 28.03–29.46% | 27.77–29.49% |

All three uncapped 16-peer runs remain at 100% under these scenarios. There is one capped run per schedule. No guided schedule was tested. The observed staggered baseline leaves at most 5/24,800 = 0.0202 percentage points of improvement on this particular run.

## Proposed next test

Keep the 400 ms publisher period, 50 ms validation window, 140 ms deadline and 250 ms heartbeat. Sixfold dilation would cut the publication rate from 40 to 6.67 messages/s while real network delays stay the same. The median cross-site delivery time in the three uncapped runs was about 31.5 ms, roughly 63% of a 50 ms window and only 10.5% of a 300 ms window.

Use a separate exploratory protocol for the next pilot. Record time quality throughout each run. Test controlled relative start shifts of −8, 0 and +8 ms between sites, shifting the local publishing and validation epochs together while keeping actual clocks unchanged. Use matched seeds, balanced ordering and repeated blocks. Preserve actual receiver admission counts. A shifted arrival may change a rejection and all subsequent forwarding, so independent live tests are needed. Test the guided policy against staggering only after fitting and freezing on independent calibration data. Predefine how to handle near-ceiling conditions and inconclusive effects before collecting new confirmatory data.

For a paired comparison, report the lower difference as guided lower minus staggered upper and the upper difference as guided upper minus staggered lower. Account for sampling variation across independent blocks separately. Keep the original gate for the existing strict protocol. If strict sub-millisecond timing is needed, test a host-local reference such as [EC2 precision time on supported instances](https://docs.aws.amazon.com/AWSEC2/latest/UserGuide/configure-ec2-ntp.html), validating both hosts independently.

## Reproduce

Run `.venv/Scripts/python.exe clock_sensitivity.py` from the setup folder. It verifies the hashes and diagnostic summaries and writes `clock-sensitivity.csv`. A cross-site offer near an edge is one within the assumed shift of a receiver window boundary. This flags potential sensitivity only. It is not a count of changed admissions. The archived diagnostic results and original calibration requirements remain unchanged.
