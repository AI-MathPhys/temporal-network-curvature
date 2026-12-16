# FABRIC live setup — preparation status, 2026-12-12

This directory contains an offline setup plan, not evidence of a live FABRIC run.
The existing local WAN emulator and its historical results are unchanged.

## Access needed from the researcher

1. Sign in at https://portal.fabric-testbed.net/ using your institutional identity.
   If you have not registered, use Sign Up, verify the email and await approval.
   Use the same identity provider on subsequent logins.
2. Join an active FABRIC project. Its owner must add you. If you need your own
   project, request Project Lead vetting through the portal, then request a project.
   Account approval alone does not confer permission to allocate resources.
3. Open https://jupyter.fabric-testbed.net/ with that identity and run FABRIC's
   supplied **Configure your Jupyter Environment** notebook. Select the project
   and configure the API token, bastion identity/key, and separate slice SSH keys.
   Keep tokens, private keys and credential configuration outside this repository.
4. Use `notebooks/fabric_access_check.ipynb` to inspect configuration and current
   resource inventory. It does not create a slice, run a trial, or change keys.
   Read-only inventory is not proof of project permissions, SSH connectivity or
   resource availability at the time of a future reservation.

Suggested project title: **Temporal-network scheduling under receiver capacity constraints**

Suggested motivation:

> We study how the timing of messages affects dissemination in distributed networks
> with limited receiver capacity. We plan to evaluate unmodified libp2p GossipSub
> across geographically separated FABRIC virtual machines, comparing matched-volume
> publishing schedules and testing predictions calibrated independently of the
> confirmation experiments. FABRIC's isolated wide-area networking will let us
> distinguish real transport variability from local emulation and release
> reproducible code and anonymized experimental measurements.

Initial requested resources: two sites (STAR and TACC, subject to availability),
one VM per site, each with 2 vCPUs, 8 GB RAM, 10 GB disk and a Basic NIC, on
L2STS with experimental subnet 10.77.0.0/24 (4 vCPUs, 16 GB RAM and 20 GB disk total).
These sizes match FABlib 2.0.9's add_node defaults; this does not establish the
account's actual permissions. Check project permissions for this
network service and resource sizes. A later geographical transfer needs a
different site pair; it must not silently extend L2STS to three sites.

At 16/32/64/128 peers this places 8/16/32/64 logical peers on each VM. Benchmark
CPU, memory, free disk and publication timing before moving to 64 or 128 peers.
If timing targets fail, diagnose the cause and increase cores or VM count where
needed. Record all allocation changes; do not mix allocations within a matched
policy block or silently exclude trials with poor outcomes.

## Prepared locally

- Separate draft `configs/protocol_fabric_live.json`.
- Deterministic 739-trial run-order generator, randomized within matched blocks.
- Exactly 800 planned publications per trial, 50 per publisher.
- Distinct seed namespaces for calibration and holdout; topology and publisher
  assignment seeds matched across policies. Capacities share topology replicates,
  so later inference must preserve that dependence.
- Local access inventory that reports presence only, without reading secrets.
- Jupyter access-check notebook and tests for matching, separation and integrity.

Run from the repository root:

```sh
python -m experiments.distributed_gossipsub.orchestrator.access_check
python -m experiments.distributed_gossipsub.orchestrator.prepare_live --out output/fabric-setup
python -m experiments.distributed_gossipsub.orchestrator.provision --sites STAR TACC --slice-name curvature-gossipsub-live --vms-per-site 1 --cores 2 --ram-gb 8 --disk-gb 10 --dry-run --manifest-out output/fabric-deployment-plan.json
python -m pytest tests/test_fabric_live_setup.py
```

The plan writer refuses to overwrite an existing directory. `SHA256SUMS` covers
the files produced by the plan writer; it is not a prediction lock or public
preregistration. Do not put measured results into the setup directory.
The legacy provisioner's defaults remain unchanged; the explicit resource flags
above select this smaller live pilot allocation.

The programme contains 3 infrastructure, 36 calibration and 700 holdout trials.
At 15 s warm-up + 20 s measurement + 5 s drain, nominal serial trial time is
8.21 hours before provisioning, readiness, clock audits, calibration optimization,
collection or retries. This is not a reservation-length or completion estimate.

## Implementation blockers verified in the current code

`peer/main.go` constructs all peers inside one process and listens on loopback.
`orchestrator/run.py` runs local processes. `orchestrator/deploy.py` builds but
does not upload anything. Turning the artificial delay off cannot fix this.
The Go source declares toolchain 1.27.3; verify the actual controller/VM toolchain
before building, and cross-compile for Linux if building on Windows.

The live implementation still needs:

- VM-local peers bound to experimental interfaces, explicit peer identities,
  permitted connection topology, and global readiness/UTC start handshakes.
- A monotonic publication scheduler and a common validator-window origin.
- Unsampled publication, validation, delivery, mesh and protocol telemetry.
  The existing validator caps event export at 2,000 and clamps negative latency;
  neither is suitable for primary live measurements.
- Actual remote uploads, coordinated execution, complete collection with hashes,
  and failure-preserving manifests.
- Calibration-only directional delay estimation, locked phase optimization and
  live analysis. Existing emulator calibration cannot serve as live calibration.

Before preregistration, settle the F5 site pair/transfer interpretation, topology
and readiness criteria, clock-error treatment, rerun policy, and secondary-test
families/tie tolerance. The configuration deliberately lists these as unresolved.
Do not launch confirmation with placeholder phases or predictions.

## Sources checked

- https://learn.fabric-testbed.net/knowledge-base/signing-up-for-a-fabric-account/
- https://learn.fabric-testbed.net/knowledge-base/creating-or-joining-a-project/
- https://fabric-fablib.readthedocs.io/en/stable/

These instructions reflect the current official documentation. Actual account,
project and site status must be established in the authenticated portal.
