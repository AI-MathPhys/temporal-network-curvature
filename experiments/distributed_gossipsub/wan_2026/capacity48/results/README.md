# GossipSub capacity crossover · 48 live trials

17 December 2026 · [Frozen implementation](https://github.com/AI-MathPhys/temporal-network-curvature/tree/20cd18d9c40f/experiments/distributed_gossipsub/wan_2026/capacity48) · [Hosted run](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50173054159)

**Both predicted directions held in all eight matched topology blocks.** With one admission per receiver per 20 ms window, A gained 7,106 timely deliveries over B. With two, B gained 14,951 over A. Both schedules achieved 100% timely delivery in the unlimited condition. All prespecified feasibility criteria passed.

## Delivery within 140 ms

Each cell combines eight trials with 198,400 possible recipient deliveries. Each topology has equal weight. Each trial involved 32 peers, 16 publishers, 800 publications and an independent GossipSub mesh. Two earlier infrastructure attempts stopped before publication. The successful deployment used eight standard shared workers across SFO2, NYC1, TOR1 and LON1. The 48 assignments ran on this single fleet.

| Capacity | A | B | Difference in favor of winner |
|---|---:|---:|---:|
| One | 139,796 (70.46%) | 132,690 (66.88%) | A by 3.58 pp |
| Two | 172,830 (87.11%) | 187,781 (94.65%) | B by 7.54 pp |
| Unlimited | 198,400 (100%) | 198,400 (100%) | Tie |

## Paired effects and robustness

All differences below are in percentage points. Positive values favor the predicted winner. The last two columns use the most conservative deadline classifications from the prespecified clock sensitivity analysis.

| Topology | A minus B at one | B minus A at two | Lower at one | Lower at two |
|---|---:|---:|---:|---:|
| 1 | 0.73 | 6.67 | -1.15 | 6.42 |
| 2 | 5.18 | 7.81 | 4.50 | 7.37 |
| 3 | 4.42 | 6.54 | 2.61 | 6.34 |
| 4 | 5.66 | 5.55 | 4.70 | 5.20 |
| 5 | 0.43 | 8.58 | -0.24 | 7.81 |
| 6 | 1.49 | 6.68 | 0.66 | 6.52 |
| 7 | 4.65 | 8.26 | 3.31 | 7.96 |
| 8 | 6.08 | 10.21 | 4.91 | 9.94 |
| **Mean** | **3.58** | **7.54** | **2.41** | **7.19** |

The primary rule passed all 48 trials. The maximum pairwise clock bound was 4.87 ms and maximum pooled publication p95 was 0.44 ms. One unlimited-A trial in block 8 exceeded the separate per-worker scheduling threshold (3.54 ms versus 3 ms). Excluding that entire block retained both directions in seven out of seven blocks, with means of 3.22 and 7.15 points. The conservative clock analysis retained positive means, although two individual contrasts at capacity one crossed zero.

## Interpretation

The original offline replay predicted 11.90 and 11.52 points. Applying the two limits to the actual uncapped validator streams from this fleet gave 8.87 and 12.42 points. Actual timely delivery gains were smaller. Rejection can change downstream message paths, and separate runs can produce different meshes. These comparisons cannot establish which mechanism accounts for the gap.

The result supports a capacity-dependent change in the preferred schedule in this setting. The prespecified decision supports independent confirmation on fresh topologies and infrastructure. The pilot alone cannot establish the effect size across deployments or the superiority of a particular scheduling algorithm.

## Evidence and accounting

- [Trials](trials.csv) contains all 48 rows. In the arm labels, 0 means unlimited. [Blocks](blocks.csv) contains matched contrasts. [Analysis](analysis.json) includes both eligibility rules. [Checksums](workers.csv) identifies 384 compressed worker streams. The full local replay reproduced the hosted analysis exactly. The [public worker archive](https://github.com/AI-MathPhys/temporal-network-curvature/releases/download/wan-capacity48-2026-12/tn-capacity48-workers.zip) contains only the 384 compressed measurement streams. The [archive digest](archive.sha256) covers the full ZIP file. Deployment records, clock-server reports and access material remain private.
- [First setup](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50123345293) failed clock qualification. The [second setup](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50126128728) lost access during account review. [Cleanup](https://github.com/AI-MathPhys/temporal-network-curvature/actions/runs/50128048874) succeeded after restoration. All fleets and temporary SSH keys were removed. Both temporary DigitalOcean tokens were revoked and the Actions secret was removed.
- Estimated compute from provisioning through verified deletion was $0.09, $2.19 and $0.47 respectively. The total estimate using unrounded amounts and allowing for 3.24 GiB of measured outbound traffic at the overage rate is $2.77 before tax. This counts the full account-lock interval and is not an invoice.

## Offline verification

From the parent directory run `python verify_results.py` with Python 3.11 or newer to check the assignments, CSV tables and paired reports. Supply the path to the downloaded ZIP as the final argument to verify each stream and reconstruct receipt rates, conservative timing intervals, validator counts and unlimited shadow contrasts. The public replay uses the recorded eligibility flags. The full audit additionally verified the private clock and deployment records.
