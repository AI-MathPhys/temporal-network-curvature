# GossipSub B Â· Capacity crossover pilot

**Prospective pilot.** The design asks whether schedule A beats B with one admission per receiver window and B beats A with two. This is a feasibility study. The prior exploratory replay used fixed delays from the shared WAN study. A reversal in real dissemination is an open question because a rejected message can stop propagating.

## Infrastructure amendment before measurement

On 17 December 2026, the DigitalOcean catalog lacked Premium Intel workers in New York and standard workers in SFO3. The approved configuration uses identical standard shared 4-vCPU, 8 GiB workers across SFO2, NYC1, TOR1 and LON1. No VMs or field measurements preceded this change. The original plan digest was `f393c3384dd28555adf2165d6ced23fc498cb9d4d8810434c609bd4159c51f2d`. Only the host list changed in the plan. All trial records including graph and send digests, phases, quality gates, and decision rules are identical. The hardware and site change may affect transfer of the historical predictions. The local rehearsal record refers to the original digest.

## Fixed design

[Plan](plan.json) Â· [Publisher phases in ms](phases.json) Â· [Canonical plan digest](plan.sha256)

Eight fresh intended topology seeds 48121701 through 48121708 each define a matched block. Each has six randomized trials, A and B crossed with unlimited (K = 0 in code), one and two admissions per receiver per 20 ms. A block shares its graph and publisher mapping. Each assignment gets fresh processes and identities. The actual GossipSub mesh may change and is recorded. This reuses the previous shared study's Go worker, topology generator and receiver rule. No phase fitting, extra calibration or retry of a measured assignment is planned.

Each trial uses 32 peers, 16 publishers, mesh degree 4 and 50 periods of 400 ms. Payloads are 512 bytes. Eight workers host four peers each by peer index modulo eight. The order is SFO2, NYC1, TOR1, LON1 repeated twice, over a WireGuard mesh. Publication lasts 20 seconds after warmup with a five-second drain. There are 800 publications, 24,800 possible recipient deliveries per trial and 1,190,400 across the plan. Missing deliveries count as failures.

Before any field measurement, startup was extended to wait for the same 6.5 ms readiness bound before each assignment (up to 15 checks eight seconds apart). The original 8 ms measurement gate, drift checks, plan and budget guards remain in force. The wait cannot repeat a started measurement and transport errors still stop the run.

## Endpoints and decisions

- Measure unique first deliveries within 140 ms of the actual publisher send attempt. Separately count eventual deliveries, offers, timely admissions and rejections. Replay each unlimited stream's actual validator ranks under K = 1 and 2. Late offers still consume capacity.
- Use complete six-trial blocks. The primary quality rule follows the shared-worker study with pooled median absolute phase error at most 1 ms and p95 at most 3 ms. Require pairwise clock envelope at most 8 ms, drift at most 1 ms, full publication, a connected mesh, and no trace drops or impossible delivery clocks. Report the stricter per-worker timing subset separately. Each worker must participate in a synchronized startup check. Fourteen chrony samples per host must cover publication. A transport or integrity failure stops the campaign, retaining partial evidence. Never silently replace a failed measurement.
- Compute A minus B at K = 1 and B minus A at K = 2 within each topology. Weight blocks equally. The decision to recommend independent confirmation requires at least seven complete blocks, each mean advantage at least 3 percentage points, both directions in at least 80% of blocks, both shadow gains positive on average and both mean conservative deadline contrasts positive under the 8 ms clock sensitivity analysis. Publish the unlimited gap even if it challenges the interpretation. No automated follow-up runs.
- A successful pilot supports confirmation on new data. It cannot isolate curvature from every window-aware optimization method. A shadow-only reversal would suggest forwarding feedback or runtime changes matter.

## Local checks

From this directory, use Go 1.27.5 and Python 3.12 or 3.13. On Windows append .exe to the binary output name. Use new directories for each rehearsal.

```sh
mkdir -p build runs
(cd worker && CGO_ENABLED=0 go build -mod=readonly -trimpath -o ../build/pilot ./cmd/wan)
python pilot.py verify
python -m unittest -v
python pilot.py short runs/smoke
python pilot.py full runs/full
python analysis.py rehearsal runs/full
```

The short mode sends 48 publications per trial. Full mode replays one six-condition block on loopback. Both are permanently ineligible for the live analysis. The full audit recomputes worker metrics and checks the schedule, timing, graph and event-file digests. See [local verification](verification.json). Local timing and delivery cannot establish WAN performance.

## Hosted run and budget

The workflows are installed in the repository under .github/workflows. Before live use, install the reviewed version on main, verify repository permissions and enable the fallback workflow. Use a fresh temporary DigitalOcean token with account, size and region read access plus Droplet and SSH-key read/create/delete and required dependencies. Store it in the GitHub Actions secret TNC_DO_TOKEN. Never put the token in this directory. Provide an RSA public encryption certificate as repository variable TNC_PUBLIC_CERT. Retain its private key outside GitHub. Validate encryption and recovery before allocating.

The manual workflow defaults to CHECK, which builds, rehearses and reads quota and the current size catalog. It creates no DigitalOcean resources. Availability can change between this check and creation. The separate RUN-48-USD3 input authorizes one hosted allocation only after budget approval. Do not rerun failed jobs. Each paid dispatch uses a distinct run identity. Check for orphaned resources before any new dispatch.

The [listed standard shared plan](https://www.digitalocean.com/pricing/droplets) s-4vcpu-8gb costs at most $0.07143 per hour under the configured check. Eight machines cost $0.57144 per hour. Allow 50â€“75 billed minutes including setup and teardown, or $0.63â€“$0.95 compute. Budget another $0.10 for up to 10 GiB counted at the [overage rate](https://docs.digitalocean.com/platform/billing/bandwidth/) before any included allowance. The $3 internal budget within the approved $10 total limit includes headroom for taxes and cleanup. This estimate excludes unusual service failures and assumes standard hosted runners on the public repository.

The runner checks cumulative outbound bytes and elapsed time before and after each assignment. It reserves at least 150 seconds and twice the largest observed transfer increment before starting another trial. Measurement stops by 95 minutes or a projected $1.85 pre-tax guard. These controls cannot cap an external invoice if cleanup or the provider fails. The main workflow removes matching VMs and the ephemeral SSH key and checks twice for an empty inventory. A separate workflow rechecks a failed or cancelled paid run. Verify cleanup independently, then revoke the temporary token and remove the GitHub secret. Neither workflow can revoke its own DigitalOcean token.

Encrypted cumulative checkpoints follow trials 12, 24 and 36. The final archive includes measurements, the run lock, budget log, cleanup receipt and analysis when successful. Decrypt with OpenSSL CMS in DER mode using the corresponding private key and certificate, then rerun analysis.py live against a copy of the live directory without an existing analysis.json. Preserve the original. Review raw records for private metadata before any public release.
