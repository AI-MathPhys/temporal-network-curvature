# Interaction organization as a controllable resource

This extension asks when a different interaction schedule reduces the resources needed to meet a service target, and when learning the microscopic response would change a decision. The [earlier investigation](../README.md) is retained. The [phase plan](PLAN.md), [prospective processing protocol](LIVE_PROTOCOL.md) and [timing repeat](REPEAT.md) document different levels of evidence.

[Results and table dictionary](../../../data/response_control/resources/) · [Service curves](../../../data/response_control/resources/service_requirements.pdf) · [Decision map](../../../data/response_control/resources/decision_boundary.pdf) · [Allocation and navigation](../../../data/response_control/resources/navigation_allocation.pdf)

## How to use the results

1. Specify a deadline from generation and what happens to unfinished work. The same schedule can look attractive when unused processing expires and quite different when work persists.
2. For a fixed initially empty FIFO, calculate the critical speed of each job with `service.spectrum`. A suffix whose work is W and slack from the first arrival to the last job's deadline is h imposes speed W/h. Take the maximum over suffixes. Jobs already late have infinite requirements and still consume work. The empirical quantile is the least speed, conditional on the entire offered history. A lower convex hull makes the computation O(n log n).
3. Separate the fraction of messages meeting the deadline from the fraction of blocks meeting that target. The second criterion is stricter in these data. Measure both when provisioning. Recheck arrival histories whenever feedback changes them.
4. For a known finite menu, first check the conventional action's maximum envelope gap. If it exceeds tolerance, see whether a different fixed action suffices. Only then ask if response measurements can help. A pure failure may still admit a randomized solution. Costs and individual variation belong in the decision before computing the certificate.
5. Compare allocations before mixing. The two-beacon confidence game has 784 labelled allocations, falling to 28 exchangeable shapes. Location uncertainty, travel and the arrival criterion require a separate simulation.

## Reproduce without private inputs or new experiments

Use a clone of the repository, Python 3.12 and the [pinned analysis environment](../requirements.txt). Run from the repository root. A new output folder is required. The analysis imports the original aggregates without altering them.

```sh
python -m pip install -r experiments/response_control/requirements.txt
python experiments/response_control/resources/rebuild.py /path/to/empty-directory
```

This rebuild uses frozen measured arrival summaries, navigation outcomes, individual-response and partner-mask aggregates. It recomputes the decision map, observation study, archive contrasts, live processing comparisons, queue simulations, allocation games, simulator transfer, plots and tests. The script does not launch traffic or submit jobs.

## Optional raw-input and simulator stages

Use a private scratch path in RC_WORK and a separate output path in SERVICE_OUTPUT. Keep the parent RC_OUTPUT unset for the checked-in parent tables. The full archive calculations need several GB of scratch. Run the following commands from this folder.

```sh
python replay.py /path/to/atlas_v1_field_measurements.zip
python full_curves.py /path/to/critical_service_curves.parquet
python heterogeneity.py
```

The [v1.2 archive](https://doi.org/10.5281/zenodo.25458490) includes the field ZIP. The replay verifies member SHA-256 values, reconstructs receiver intervals, retains positive ranks, then sorts by receive time stably. Timing follows the [Go worker](../../distributed_gossipsub/peer/cmd/wan/main.go). The caller supplies seconds to the service solver. A common counterfactual deadline of 140 ms starts at the logged Sent time. These historical logs do not measure any holding time before publication. Capped runs remain conditional on the recorded offer histories. Full CDFs are deterministic from the inputs, with one list of sorted critical rates per run. The 70 comparison curves are included in Git. The larger all-run file is generated locally. Heterogeneity requires private blocks from the [original preparation step](../README.md). Only aggregate quantities are exported.

For a simulator replication install the [official Robotarium Python simulator](https://github.com/robotarium/robotarium_python_simulator) at revision `2b1b6136a242c164e53081b794ebf10d904cbaae` in a separate environment. The study used Python 3.12, NumPy 2.2.6 and CVXOPT 1.3.2. Point the simulator output at the directory RC_WORK/resources/robot. Use the analysis interpreter to collect the observations. Use a new cache for an independent rerun.

```sh
/path/to/simulator/python robot_holdout.py /private/RC_WORK/resources/robot --workers 6
python allocation.py collect
```

This overrides only the scheduled pairings and response parameters of the existing protocol 1.3 Python template. Physical motion, initialization, unicycle safety filter, stop and diagnostics are unchanged. No physical jobs are submitted. Two Gaussian sensing conditions use a single minimum observation and a running mean for the estimated target, with 12 or 38 cm per-coordinate noise. These are controlled localization errors rather than new sensor measurements.

## Optional fresh local service test

Use an otherwise idle computer and a new SERVICE_OUTPUT. Run `python live.py pilot`. Preserve its result, and copy the frozen live_lock.json to the new destination before running `python live.py holdout` to replicate the original design. Each invocation uses only local UDP sockets. Repeating the same assignments in a second directory is a timing sensitivity, not an independent confirmation. The three live source files are byte-normalized and hashed by the lock. Do not rewrite them while reproducing it.

A 512-byte datagram carries 500 body bytes. A half-unit scans the entire body 20 times and checks its sum. The worker enforces a real minimum interval inside each job. The work and any scheduling delay are included in the measured time. The rate is a receiver budget, not a purchased core or a measured watt. The working hypothesis was at least 20% lower rate than the strongest conventional policy. The primary comparison retained every assigned block, including poor timing. A repeat was specified after observing timing contention.

## Technical context

The completion recursion is classical. See [Lindley's single-server queue](https://doi.org/10.1017/S0305004100028620) and [Le Boudec and Thiran on network calculus](https://leboudec.github.io/netcal/). [Shenango](https://www.usenix.org/conference/nsdi19/presentation/ousterhout) and [Caladan](https://www.usenix.org/conference/osdi20/presentation/fried) motivate adaptive resource controls. We did not implement these systems. The simultaneous certificate uses [Hoeffding's inequality](https://doi.org/10.1080/01621459.1963.10500830). The alternative one-rank design uses the [DKW–Massart result](https://doi.org/10.1214/aop/1176990746). Neither result licenses treating correlated contacts as independent windows.
