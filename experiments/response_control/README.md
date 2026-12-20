# Response-selective and robust control

[**Follow-up study · Resource requirements and the limits of mechanism-independent control**](resources/)

**Which schedule should we choose before learning how a system responds to repeated contacts?** This companion investigation derives a finite decision problem, evaluates it on the Atlas and tests the limits of transfer to full cascades, physical systems and queues. It is separate from the frozen Atlas pipeline.

[Analysis plan](PROTOCOL.md) · [Theory and proofs](THEORY.md) · [Literature](LITERATURE.md) · [Local transport protocol](LOOPBACK.md) · [Tables and dictionary](../../data/response_control/) · [Summary](../../data/response_control/summary.json)

![Decision evidence from the Atlas, archived networks and local UDP trials](../../data/response_control/response_control.png)

## What changed our recommendation

* Across 238 networks in 110 families, pure minimax incurred 1.094 percentage points of mean worst loss on later windows. The scenario baseline gave 1.140 and the mixed decision gave 1.125. A single diversification operation chosen on other families achieved 0.396. Choosing the operation directly and optimizing earlier-window diversity are different rules.
* Of 49 screened collective comparisons, 26 predicted both signs locally. Fifteen retained them in simulation. Only two of the 49 improved both outcomes by over one point. Activity-preserving social experiments are model comparisons, with no clinical interpretation.
* Fixed-record capacity arithmetic has practical value. Guided scheduling crossed 90% pooled admission at one slot instead of two. At that capacity only five of ten blocks met the target. The mixture selected on earlier records improved fixed-record regret, but the live deadline advantage was inconclusive.
* On the nine initially uncertain Atlas cases in the response bank, two regret-directed measurements sufficed on every simulated path. The savings over information gain were below the practical threshold.
* The fresh UDP test selected delay compensation in every primary role. The slotted secondary mixture underperformed the better specialist. This test measures loopback arrival times, with virtual capacity and FIFO service. No remote or paid field experiment was run for this extension.

## Rebuild without event-level access

From the repository root use Python 3.12 in an isolated environment. The destination must be empty. The script first copies the deposited input tables, including measured trials and simulated outcomes. It then rebuilds decision summaries, queue simulations, measurement games, figures and checks. It never starts a new transport run. The exact environment is in [requirements.txt](requirements.txt).

```sh
python -m pip install -r experiments/response_control/requirements.txt
python experiments/response_control/reproduce.py /path/to/new-output
```

The method reports elapsed solver time. That column varies by machine. The solver is checked against dual bounds. See [validation](validation/) for exact enumeration, budget, temporal-order, noise, source-count and timing-gate checks. Original hardware extracts and synthetic outcomes are kept distinct. The frozen [Atlas v1.2 record](https://doi.org/10.5281/zenodo.25458490) supplies the parent studies, not these later results. Use the [permanent DOI](https://doi.org/10.5281/zenodo.25033849) for the Atlas as a whole.

## Regenerate from authorized source material

The event-level build is optional. Obtain the source shards subject to the parent terms. Never commit the path map, credentials, per-person logs or temporary event blocks. Use a separate scratch directory and start with copies of the deposited source manifest and observational files. Set the following variables, adapting path syntax to the shell.

```sh
export RC_WORK=/path/to/private-cache
export RC_OUTPUT=/path/to/output
export PYTHONPATH="$PWD/experiments/response_control:$PWD/src"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMBA_NUM_THREADS=1
cp data/response_control/sources.csv "$RC_OUTPUT/"
cd experiments/response_control
python prepare_blocks.py /path/to/private-map.json
python benchmarks/atlas.py --workers 5
python benchmarks/decisions.py
python benchmarks/human_contacts.py --workers 5
python extract_field.py /path/to/atlas_v1_field_measurements.zip
```

On Windows, use a semicolon in PYTHONPATH. The map is a JSON object from each dataset_id to an authorized local NPZ, NPZ.zst or the ZIP indicated by the member field. Inputs must match the original contiguous-loader representations. The loader repacks the large ca-cit-hepph shard losslessly if necessary so the historical small-file sorting path applies. Apply the supplied seconds factors exactly once. Mangal handling expects the legacy shard and removes 14,141 surviving undated pairs after the original drop-self step. Five more undated self interactions had already been removed. The block audit records the reference count check where a reference exists. The clock is recomputed before window sampling. Keep the output separate from existing Atlas tables.

The local selection uses the parent horizon eligibility and adapted matched-start routine. The primary cohort spans all 354 records, with 1,991 of 2,026 network–horizon pairs yielding windows. See eligibility.csv for the 35 exclusions. There were 8,972 primary windows plus 81 from the two application-only sites. The projection ceiling excludes large group windows. A source sample is fixed before generating alternatives. The selector learns from disjoint earlier windows, but edits are computed on a known schedule. These results concern conditional rule transfer. The social comparisons use inferred groups, never protected attributes. The strict-time pair implementation in causal_certification.py commits infection state only after a full timestamp. Reusing an event-level snapshot across different rows without batching can spuriously allow same-time paths.

## Optional new loopback replication

With the environment above, point RC_OUTPUT to a fresh, empty directory. Use a quiet host. These commands open only local UDP sockets. New timings depend on the operating system and cannot reproduce historical packets exactly.

```sh
python benchmarks/loopback.py pilot
python benchmarks/batched.py lock
python benchmarks/loopback.py confirm
python benchmarks/batched.py test
```

The original [gate criteria](LOOPBACK.md) and [calibration lock](../../data/response_control/loopback_lock.json) were committed before the holdout, including the additional [slotted-menu lock](../../data/response_control/batch_lock.json). The original source formatting is retained in those two drivers to preserve the hashes. The mixed reset endpoint is the expected outcome under randomization. The persistent diagnostic actually switches templates within a stream. Successful packet receipt does not imply clock quality. The release reports all assignments alongside complete passing blocks.

## Scope of claims

The exact reduction holds for a fixed menu and fixed arrival records. Control of multi-step propagation, schedules with feedback, inference from a small number of windows and transfer to another host are separate questions. The numerical response-identification experiment uses a finite bank under bounded error. Its continuous counterpart is demonstrated on a small LP only. The prospective test did not satisfy the practical criterion for a main figure. Wide-area confirmation would require a new independent calibration, a deployment-specific power calculation and fresh authorization.
