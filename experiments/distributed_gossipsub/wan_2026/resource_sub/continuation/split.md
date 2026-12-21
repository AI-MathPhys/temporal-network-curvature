# F3 interruption and remaining 64 assignments

The [Singapore run](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50859282154) completed F2 and the first 128 F3 assignments. F3 stopped at the 6.5 ms readiness check before assignment 129. All 128 starts have summaries and passed quality checks. No manifest exists for 129. Both cleanups were verified. SHA-256 of the encrypted F3 archive is `b27f2250c0eb449c95f7d726651f2908dae9a52faae6b81549b84855c0603c1f`.

The final launch uses one separate deployment at the same four sites, with the same worker, timing checks, 140 ms deadline, order, allocations and schedules. Only assignments 129–192 are eligible. The launcher verifies their ordered names against a separate SHA-256. The 64 runs contain the last 16 assignments of block 6 followed by blocks 7 and 8.

Retain all observations. Exclude block 6 from matched comparisons on either deployment because it spans different machines. Report F2 (8 blocks), F3a (5) and F3b (2) independently. Only F2 can be evaluated under the original 7-of-8 criterion in Singapore. Treat the other two samples as descriptive checks. Do not pool F3a and F3b to meet the single-deployment requirement. No three-deployment confirmation of the Amsterdam result is possible here.
