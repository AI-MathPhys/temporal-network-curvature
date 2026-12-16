"""Scientific matching and no-overwrite checks for offline FABRIC preparation."""
import csv
import hashlib
import json
from collections import Counter, defaultdict

import pytest

from experiments.distributed_gossipsub.orchestrator.prepare_live import BASE, make_plan, write_bundle
from experiments.distributed_gossipsub.orchestrator.provision import provision_l2sts_slice


@pytest.fixture
def cfg():
    return json.loads((BASE / 'configs/protocol_fabric_live.json').read_text())


def test_counts_matching_and_calibration_separation(cfg):
    rows = make_plan(cfg)
    assert Counter(r['stage'] for r in rows) == {'F0': 3, 'F1': 36, 'F2': 250, 'F3': 150, 'F4': 150, 'F5': 150}
    assert len({r['run_id'] for r in rows}) == 739
    assert all(r['scheduled_messages'] == 800 and r['messages_per_publisher'] == 50 for r in rows)
    blocks = defaultdict(list)
    for r in rows:
        blocks[r['block_id']].append(r)
    for block in blocks.values():
        assert len({r['topology_seed'] for r in block}) == 1
        assert len({r['schedule_seed'] for r in block}) == 1
        assert len({r['val_cap'] for r in block}) == 1
        assert len({r['schedule'] for r in block}) == len(block)
    calib = {r['topology_seed'] for r in rows if r['stage'] in ('F0', 'F1')}
    held = {r['topology_seed'] for r in rows if r['requires_prediction_lock']}
    assert not calib & held
    assert rows == make_plan(cfg)


def test_invalid_live_design_refused(cfg):
    cfg['artificial_wan_delay_ms'] = 24
    with pytest.raises(ValueError, match='artificial WAN'):
        make_plan(cfg)
    cfg['artificial_wan_delay_ms'] = 0
    cfg['stages']['F1']['schedules'].append('curvature_guided')
    with pytest.raises(ValueError, match='Calibration'):
        make_plan(cfg)


def test_bundle_integrity_and_no_overwrite(cfg, tmp_path):
    out = tmp_path / 'plan'
    summary = write_bundle(cfg, out)
    assert summary['total_trials'] == 739
    assert summary['predictions_frozen'] is False
    assert summary['resource_plan'] == {'vms': 2, 'total_vcpus': 4, 'total_ram_gb': 16, 'total_disk_gb': 20}
    with (out / 'experimental_run_order.csv').open(newline='') as f:
        assert len(list(csv.DictReader(f))) == 739
    for line in (out / 'SHA256SUMS').read_text().splitlines():
        digest, name = line.split('  ', 1)
        assert hashlib.sha256((out / name).read_bytes()).hexdigest() == digest
    with pytest.raises(FileExistsError):
        write_bundle(cfg, out)


def test_small_slice_and_subnet_are_honored():
    manifest = provision_l2sts_slice(slice_name='offline-test', sites=['STAR', 'TACC'],
        vms_per_site=1, cores=2, ram_gb=8, disk_gb=10,
        subnet_cidr='10.78.0.0/24', dry_run=True)
    assert len(manifest['nodes']) == 2
    assert [n['exp_ip'] for n in manifest['nodes']] == ['10.78.0.10', '10.78.0.11']
    assert all((n['cores'], n['ram_gb'], n['disk_gb']) == (2, 8, 10) for n in manifest['nodes'])
    with pytest.raises(ValueError, match='distinct'):
        provision_l2sts_slice(slice_name='bad', sites=['STAR', 'STAR'], dry_run=True)
    with pytest.raises(ValueError, match='positive'):
        provision_l2sts_slice(slice_name='bad', sites=['STAR', 'TACC'], cores=0, dry_run=True)
