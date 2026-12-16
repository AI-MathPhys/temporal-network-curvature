"""Offline preparation only: creates plans, never allocates or executes trials."""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import random
from collections import Counter
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]


def make_plan(cfg: dict) -> list[dict]:
    if cfg['execution_mode'] not in ('fabric_live', 'digitalocean_live'):
        raise ValueError('Expected a dedicated live configuration')
    if cfg['artificial_wan_delay_ms'] or cfg['artificial_wan_jitter_ms']:
        raise ValueError('Primary live trials cannot use artificial WAN delays')
    duration_ms = cfg['measurement_seconds'] * 1000
    period_ms = cfg['publisher_period_ms']
    if period_ms <= 0 or duration_ms <= 0 or duration_ms % period_ms:
        raise ValueError('Measurement duration must be a positive integral number of periods')
    count = int(duration_ms // period_ms)
    rows = []
    for stage_idx, (stage, spec) in enumerate(cfg['stages'].items()):
        if spec['peers'] < cfg['n_publishers']:
            raise ValueError('Publishers cannot exceed peers')
        if stage in ('F0', 'F1') and 'curvature_guided' in spec['schedules']:
            raise ValueError('Calibration cannot contain the optimized intervention')
        # Seed namespaces are disjoint by stage; topology stays matched across
        # policies and capacities for a replicate. Statistical resampling must
        # retain this dependence across capacity-specific blocks.
        for rep in range(spec['repeats']):
            topology_seed = cfg['seed'] + stage_idx * 100_000 + rep
            capacities = list(spec['capacities'])
            random.Random(topology_seed + 20_000).shuffle(capacities)
            for capacity in capacities:
                block = f'{stage}_r{rep:02d}_k{capacity}'
                policies = list(spec['schedules'])
                random.Random(topology_seed + 30_000 + capacity).shuffle(policies)
                for policy in policies:
                    rows.append({
                        'order': len(rows) + 1,
                        'run_id': f'{block}_{policy}', 'block_id': block,
                        'stage': stage, 'role': spec['role'],
                        'replicate': rep, 'topology_seed': topology_seed,
                        'schedule_seed': topology_seed + 40_000,
                        'n_nodes': spec['peers'], 'n_publishers': cfg['n_publishers'],
                        'mesh_degree': spec['mesh_degree'], 'val_cap': capacity,
                        'schedule': policy, 'measurement_seconds': cfg['measurement_seconds'],
                        'messages_per_publisher': count,
                        'scheduled_messages': count * cfg['n_publishers'],
                        'requires_prediction_lock': stage not in ('F0', 'F1'),
                        'site_pair': '|'.join(cfg['sites']) if stage != 'F5' else
                                     '|'.join(cfg.get('geographical_transfer_sites') or ['UNRESOLVED']),
                        'execution_mode': cfg['execution_mode'], 'status': 'planned_not_executed',
                    })
    return rows


def write_bundle(cfg: dict, out: Path) -> dict:
    rows = make_plan(cfg)
    # Never overwrite a prior plan or accidentally replace returned results.
    out.mkdir(parents=True, exist_ok=False)
    protocol = out / 'protocol_fabric_live.json'
    protocol.write_text(json.dumps(cfg, indent=2) + '\n', encoding='utf-8')
    plan = out / 'experimental_run_order.csv'
    with plan.open('w', newline='', encoding='utf-8') as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    per_run = cfg['measurement_seconds'] + cfg['warmup_seconds'] + cfg['drain_seconds']
    infra = cfg['infrastructure']
    vms = len(cfg['sites']) * infra['vms_per_site']
    summary = {
        'status': 'setup_only_not_executed', 'total_trials': len(rows),
        'stage_counts': dict(Counter(r['stage'] for r in rows)),
        'nominal_serial_runtime_hours_excluding_all_overhead': len(rows) * per_run / 3600,
        'resource_plan': {'vms': vms, 'total_vcpus': vms * infra['cores_per_vm'],
                          'total_ram_gb': vms * infra['ram_gb_per_vm'],
                          'total_disk_gb': vms * infra['disk_gb_per_vm']},
        'not_a_resource_reservation': True,
        'protocol_sha256': hashlib.sha256(protocol.read_bytes()).hexdigest(),
        'run_order_sha256': hashlib.sha256(plan.read_bytes()).hexdigest(),
        'predictions_frozen': False,
        'unresolved': cfg['open_design_decisions'],
    }
    (out / 'setup_summary.json').write_text(json.dumps(summary, indent=2) + '\n', encoding='utf-8')
    files = sorted(p for p in out.iterdir() if p.is_file())
    (out / 'SHA256SUMS').write_text(''.join(
        f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}\n' for p in files
    ), encoding='utf-8')
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--config', type=Path, default=BASE / 'configs/protocol_fabric_live.json')
    parser.add_argument('--out', type=Path, required=True, help='New directory; existing directories are refused')
    args = parser.parse_args()
    print(json.dumps(write_bundle(json.loads(args.config.read_text(encoding='utf-8')), args.out), indent=2))


if __name__ == '__main__':
    main()
