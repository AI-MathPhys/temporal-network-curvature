# DigitalOcean local validation

Rehearsals on one Windows workstation using separate processes over loopback. No DigitalOcean resources, cloud measurements or frozen live predictions.

The full synchronized checks exercise the maximum 128-peer configuration, K=2. Full F0 uses the pilot workload at 16 peers. The full F0 check exercises 16 peers with regular publishing, no validator cap and standard warmup. Short checks use 48 messages and a shorter warmup. They are stress checks only. The first group shows the original Go timer. The second uses a Windows-specific high-resolution wait. The Linux scheduler is unchanged.

| Layout | Protocol | Messages published / planned | Mesh | Median error (ms) | p95 error (ms) | Quality |
|---|---|---:|---|---:|---:|---|
| 2 workers | primary_F0_r00_k0_regular | 48 / 48 | True | 0.463 | 9.079 | Review |
| 2 workers | primary_F1_r00_k2_bursty | 48 / 48 | True | 0.413 | 5.013 | Review |
| 2 workers | primary_F4_r00_k2_staggered | 48 / 48 | True | 0.351 | 0.863 | Pass |
| 2 workers | primary_F4_r00_k2_synchronized | 48 / 48 | True | 0.567 | 1.002 | Pass |
| 8 workers | robust_F0_r00_k0_regular | 48 / 48 | True | 0.525 | 5.453 | Review |
| 8 workers | robust_F1_r00_k2_bursty | 48 / 48 | True | 0.402 | 3.907 | Review |
| 8 workers | robust_F4_r00_k2_staggered | 48 / 48 | True | 0.394 | 2.044 | Pass |
| 8 workers | robust_F4_r00_k2_synchronized | 48 / 48 | True | 0.467 | 0.794 | Pass |
| 2 workers | primary_F0_r00_k0_regular | 800 / 800 | True | 0.408 | 5.267 | Review |
| 2 workers | primary_F4_r00_k2_synchronized | 800 / 800 | True | 0.299 | 0.780 | Pass |
| 8 workers | robust_F4_r00_k2_synchronized | 800 / 800 | True | 0.301 | 0.562 | Pass |

## Windows timer retest

| Layout | Protocol | Messages published / planned | Mesh | Median error (ms) | p95 error (ms) | Quality |
|---|---|---:|---|---:|---:|---|
| 2 workers | primary_F0_r00_k0_regular | 48 / 48 | True | 0.307 | 0.689 | Pass |
| 2 workers | primary_F1_r00_k2_bursty | 48 / 48 | True | 0.348 | 0.669 | Pass |
| 2 workers | primary_F4_r00_k2_staggered | 48 / 48 | True | 0.315 | 0.608 | Pass |
| 2 workers | primary_F4_r00_k2_synchronized | 48 / 48 | True | 0.154 | 1.896 | Pass |
| 8 workers | robust_F0_r00_k0_regular | 48 / 48 | True | 0.263 | 0.572 | Pass |
| 8 workers | robust_F1_r00_k2_bursty | 48 / 48 | True | 0.313 | 0.698 | Pass |
| 8 workers | robust_F4_r00_k2_staggered | 48 / 48 | True | 0.300 | 0.708 | Pass |
| 8 workers | robust_F4_r00_k2_synchronized | 48 / 48 | True | 0.378 | 4.881 | Review |
| 2 workers | primary_F0_r00_k0_regular | 800 / 800 | True | 0.301 | 0.608 | Pass |

The target is median ≤1 ms and p95 ≤3 ms. Report all final-run checks, including timing misses. Earlier experimental builds and incomplete diagnostics are retained under rehearsals outside the package. Raw files are accompanied by SHA-256 checksums.

Each full campaign starts with an infrastructure gate. Clock uncertainty across VMs, Linux timing, quota, cloud-init, network routes, host verification, actual peering charges and 140 ms reach under WAN delay remain unverified.

Local checks passed for Python (12 tests), Ruff, Go vet, Windows / Linux amd64 compilation, Terraform validate and four mock-provider tests.

## Worker SHA-256

* wan.exe 0473a3eedce0562e8f52a825d24ff47797bfb767e3f519abcc3c0f8847f8fea8
* wan-linux 3466e215cdf654948eca4f5ed0f84baf345fa2a52c06a17dd25ebb563a9c9708
