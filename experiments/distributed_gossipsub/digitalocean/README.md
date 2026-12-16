# DigitalOcean GossipSub study

**Local preparation only.** The controller has no provisioning or deletion capability. Terraform is separate. This checkout includes a portable Go 1.27.5 compiler, Terraform 1.13.5, NumPy 2.5.5, a local Windows worker and a cross-compiled Linux amd64 worker in the parent directory. Run the PowerShell examples from the source checkout.

## Experiments

| Campaign | Layout | Stages | Trials | Nominal time | CPU-optimized compute only |
|---|---|---|---:|---:|---:|
| Primary | SFO3, NYC3, one VM each | F0–F4 | 589 | 6 h 32 m 40 s | $1.64 |
| Primary transfer | TOR1, LON1, one VM each | F5 | 150 | 1 h 40 m | $0.42 |
| Robustness | SFO3, NYC3, TOR1, LON1, two VMs each | independent F0–F4 | 589 | 6 h 32 m 40 s | $6.54 |

The primary campaign keeps all 739 planned trials. F5 reuses the first pair's frozen schedule on a second pair without recalibration. Use only two machines at once for this campaign. The robustness study has its own seeds and phase fit. Its focus is the 128-peer F4 comparison. Repeating F5 there would need another four-region design, so I omitted it. These are design decisions for review before live testing. Do not pool both campaigns as replications of one topology.

The workload is 16 publishers, 50 scheduled messages each, 512 bytes, 400 ms period, 50 ms validation windows, 140 ms deadline, 15 s warmup, 20 s publication and 5 s drain. F0 has three 16-peer readiness trials. F1 has 36 calibration trials at 32 peers. F2–F4 cover 32, 64 and 128 peers. F5 uses 64. Each worker owns every W-th peer starting at its slot, where W is worker count. Publishers 0–15 are evenly divided. The layout order alternates regions before placing second workers.

Each c-4 has 4 dedicated vCPUs, 8 GiB RAM and 50 GiB local disk. At [advertised rates](https://www.digitalocean.com/pricing/droplets) of $0.125 per VM-hour, the nominal minimum is $8.60 combined. Plan $25–40 for both including setup, possible reruns and [cross-datacenter peering](https://docs.digitalocean.com/products/networking/vpc/details/pricing/) at $0.01/GiB. This is an estimate, not a spend cap. The account check retrieves the current size rate. Time between commands, approvals and any idle resources is billable. Do not leave VMs idle waiting for the next stage. Stopping a Droplet does not end billing.

## Local commands

```powershell
$py = '../.venv/Scripts/python.exe'
$mod = 'experiments.distributed_gossipsub.digitalocean'
$tf = '../terraform.exe'
$dir = 'experiments/distributed_gossipsub/digitalocean/infra'
& $py -m $mod plan ../new-plans
& $py -m $mod rehearse ../new-rehearsals --binary ../wan.exe --short
& $py -m pytest -q tests/test_do_gossip.py tests/test_fabric_live_setup.py
& $tf "-chdir=$dir" validate
& $tf "-chdir=$dir" test
```

Use new output folders. Omit --short for 800-message loopback checks. The mock provider runs only offline plans. The provider ZIP was matched to the official registry SHA-256 before local initialization from a Windows-only mirror. The lock file covers Windows amd64. Fresh installations can use Terraform init with the official registry. The pinned provider is digitalocean/digitalocean 2.109.0.

Rebuild from the source root in a new PowerShell session if necessary.

```powershell
$env:GOPATH = (Resolve-Path ..).Path + '\gopath'
$env:GOCACHE = (Resolve-Path ..).Path + '\go-build'
$env:CGO_ENABLED = '0'
$env:GOARCH = 'amd64'
$env:GOOS = 'windows'
../go/bin/go.exe -C experiments/distributed_gossipsub/peer build -mod=readonly -trimpath -o ../../../../wan.exe ./cmd/wan
$env:GOOS = 'linux'
../go/bin/go.exe -C experiments/distributed_gossipsub/peer build -mod=readonly -trimpath -o ../../../../wan-linux ./cmd/wan
```

## Next step without renting

Sign into [DigitalOcean](https://cloud.digitalocean.com/). Check account status, remaining Droplet slots, and whether CPU-optimized sizes are enabled. Two free slots suffice for the pilot. Eight are needed only later. If desired, run the following interactive, GET-only check locally with a temporary read-only token. It reads account, Droplets, sizes, regions and SSH key IDs. It never prints the token. Do not paste a token into chat. Check the returned hourly price. Advertised regions do not guarantee capacity.

```powershell
& $py -m "$mod.access" --read-account
```

Use a dedicated SSH public key registered in the team and a private key accessible via the local SSH agent. Keep the IoT-LAB key separate. Use a single operator public IPv4 /32 in the firewall. Confirm that operator IP will be stable while running. No token, key material, state or inventory is tracked in this source package.

## Live operations after separate rental authorization

1. Set the scoped DigitalOcean provider credential outside source control. Use a separate Terraform workspace per layout (primary, transfer, robust), a registered public key ID, and your /32 address. Review a saved plan and the firewall before applying anything. Never target a team where these names or tags are already in use. Peering must be active before boot so that [routes are installed](https://docs.digitalocean.com/products/networking/vpc/how-to/update-peering-routes/). If peering conflicts with reserved ranges, choose permitted non-overlapping CIDRs before creating VMs.
2. Start only the primary pair. An applied Terraform workspace emits an inventory in worker order. Export it with the command below and verify host keys in the Droplet console before saving them to known_hosts. The controller uses strict SSH host verification. Cloud-init installs chrony. Check VM load, clock tracking, capacity and private routes during F0. The controller uses workstation UTC to propose a future start, so keep the Windows clock synchronized. Do not let the controller sleep.
3. Run F0 once with --limit 1. Inspect telemetry, then finish the remaining F0 and F1 with the same output directory and executable. Each invocation checks earlier outputs before resuming. No missing, modified, or low-quality trial is silently replaced. If a trial is invalid, preserve the directory and review the reason before deciding whether to rerun the entire matched block. Do not selectively replace unfavorable outcomes.
4. Run freeze once after F1. Review and externally timestamp the returned hash and predictions before starting F2. Preserve it for F2, F3 and F4. Review costs and transport counters between stages. Terminate the primary layout after confirming downloads. Use the transfer layout for F5, same primary campaign directory and lock. The 8-VM layout uses --campaign robust, a separate directory and a fresh F0/F1 calibration, freeze and F2–F4.
5. Results are streamed back over SSH, compressed and hashed locally. After every session or failure, check local results, review a Terraform destroy plan for that workspace and remove only its owned resources. Verify no Droplets are left in the control panel. Keep state until cleanup is confirmed. Terraform can leave default VPC networks if a region had no prior default. There is no automatic timeout on billing.

The following examples require existing, explicitly authorized VMs. They cannot create VMs. The example path for the private key must match the registered public key.

```powershell
& $tf "-chdir=$dir" output -json inventory | Set-Content -Encoding utf8 ../inventory-primary.json
$launch = @('--binary','../wan-linux','--inventory','../inventory-primary.json','--key',"$env:USERPROFILE/.ssh/tnc_do",'--campaign','primary')
& $py -m $mod live ../live-primary @launch --stage F0 --limit 1
# After reviewing the first output
& $py -m $mod live ../live-primary @launch --stage F0
& $py -m $mod live ../live-primary @launch --stage F1
& $py -m $mod freeze ../live-primary --campaign primary --binary ../wan-linux
# Use the independently recorded digest
& $py -m $mod live ../live-primary @launch --stage F2 --lock-sha256 $recordedDigest
& $py -m $mod report ../live-primary --campaign primary --binary ../wan-linux
```

## Measurement and interpretation

* All peer IDs are generated at startup and exchanged through the controller. TCP binds to the VPC addresses in live mode. There is no public discovery or delay emulation. The same pinned Go libp2p and pubsub libraries and mesh parameters are used in both layouts. Matched policies share intended edges and seeds. Actual mesh choices can differ. Initial and pre-publication graphs, graft and prune times, and peer-level raw measurement events are retained.
* Each worker converts the same UTC epoch into a monotonic timer. A single scheduler per Linux VM uses a final 1.5 ms wait loop. Windows rehearsals use a process-local high-resolution waitable timer and a 0.5 ms final wait loop. Late sends are measured. The controller requires complete peer logs, all publication attempts, no send failures or tracer drops, median absolute error at most 1 ms and p95 at most 3 ms. A directed graph search checks mutual reachability at startup and before publication. The interval for deadline reach includes ±1 ms on cross-worker deliveries. Negative delays are preserved.
* Live clock checks use the two largest chrony bounds (absolute system offset plus root dispersion plus half root delay) before and after each trial. Total must be at most 1 ms. Standard cloud NTP may fail this stringent test. The check is an estimate, not an independent clock calibration. Confirm timing on actual hosts before interpreting results. No tuning or deadline changes after seeing holdouts. Inspect resources.json for CPU ticks, memory, and private interface traffic. RPC byte totals are serialized protocol bytes, not billable traffic.
* Uncapped periodic F1 events supply whole empirical delay blocks across publisher/receiver pairs. The optimizer models a circular 400 ms period in 50 ms bins with missing offers and self-exclusion. It searches a 5 ms grid at K=2 from staggered phases and 16 seeded starts using 100 common training draws and 1,000 fresh evaluation draws. Predicted overflow covers three periodic schedules at four capacities. It is a baseline model of validator load, not a numerical prediction of deadline reach. The same phases transfer to larger sizes and F5. Rank histograms and admission records allow exact cap checks.
* The primary endpoint is the fraction of 800 scheduled messages times N−1 eligible receivers delivered within 140 ms of the send attempt. The report gives paired effects and two-sided sign-flip tests for ten complete replicate pairs per cell. Primary F2 K=2 compares guided and staggered runs. Robust F4 K=2 is a separate check. Other cells are exploratory. Do not infer WAN effects from local rehearsal numbers.
* Manifest files include private network addresses. Keep them in local result folders. No measurements or hashes have been published by this setup.
