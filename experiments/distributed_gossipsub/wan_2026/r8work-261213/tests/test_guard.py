"""Conservative budget accounting and progress checks with synthetic counters."""
import json
from pathlib import Path
import pytest
import guard
def test_total_network(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    monkeypatch.setattr(guard,'start_file',tmp_path/'start')
    guard.start_file.write_text('0')
    monkeypatch.setattr(guard.time,'time',lambda: 36000)
    def record(egress):
        def fields(n):return 'eth: 0 0 0 0 0 0 0 0 '+str(n*2**30)
        Path('resources.json').write_text(json.dumps([{'after':{'eth0:':fields(egress),'eth1:':fields(1),'wg0:':fields(egress)}}]*8))
        return guard.usage_update(tmp_path)
    assert record(2)['total_tx_GiB']==24
    assert guard.status()['estimate']==pytest.approx(7.92)
    assert not guard.status()['stop']
    with pytest.raises(RuntimeError):record(0)
    assert record(101)['stop']
