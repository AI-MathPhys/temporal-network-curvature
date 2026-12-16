# FABRIC Distributed GossipSub v1.1 Programme

See [wide-area field experiments](wan_2026/) for the DigitalOcean deployments, data and paired comparisons. The [FABRIC setup](LIVE_SETUP.md) and the local benchmark below describe separate work.

Implements the refactored unmodified `go-libp2p` GossipSub v1.1 (`v0.41.1` / `go-libp2p-pubsub v0.13.1`)
peer harness (`peer/`), FABlib L2STS multi-site VM orchestrator (`orchestrator/`), calibration-based
curvature-guided phase optimizer (`predict.py`), and out-of-sample generalization analysis (`analyze.py`).

## Run Staged Local Two-Site TCP-WAN Benchmark (F0 -> F1 -> F2 -> F3)

```bash
python -m experiments.distributed_gossipsub.orchestrator.deploy
python -m experiments.distributed_gossipsub.orchestrator.run --workers 4
python -m experiments.distributed_gossipsub.analyze
```

## Executing on Live Multi-Site FABRIC VMs

1. Enroll via CILogon and join an approved project at https://portal.fabric-testbed.net.
2. Provision a two-site L2STS slice via `python -m experiments.distributed_gossipsub.orchestrator.provision --sites STAR TACC`.
3. Deploy `peer/gossipsub_peer` with `-wan-delay-ms 0` (native physical WAN latency) using `orchestrator/deploy.py --manifest manifests/slice_manifest.json`.
4. Archive all results off VM disks and release the slice via `orchestrator/cleanup.py`.
