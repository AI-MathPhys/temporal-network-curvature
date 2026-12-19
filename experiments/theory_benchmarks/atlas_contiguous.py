"""Contiguous Atlas block selection shared by characterization and spreading."""
from __future__ import annotations
import json
import math
from pathlib import Path
from typing import Any
import numpy as np

ALLOWED_META_EVENT_CLASSES = {
    "",
    "native_event",
    "derived_event",
    "source_defined_temporal_edge",
    "native_observation",
}


def load_fast_contiguous_csr(path: Path, max_events: int) -> dict[str, Any] | None:
    """Fast contiguous CSR loader handling huge (>100 MB) streams & zero-span seed-graph prefixes."""
    import zipfile
    import numpy.lib.format as npfmt
    from atlas_io import compute_mu

    def _read_npy_prefix(zf: zipfile.ZipFile, name: str, n_elem: int, offset_elem: int = 0) -> np.ndarray | None:
        if name not in zf.namelist():
            return None
        with zf.open(name, "r") as fh:
            v = npfmt.read_magic(fh)
            if v == (1, 0):
                shape, _, dtype = npfmt.read_array_header_1_0(fh)
            elif v == (2, 0):
                shape, _, dtype = npfmt.read_array_header_2_0(fh)
            else:
                shape, _, dtype = npfmt._read_array_header(fh, v)
            total = int(shape[0]) if shape else 0
            if offset_elem >= total:
                return np.empty(0, dtype=dtype)
            if offset_elem > 0:
                # Stream skip in chunks
                rem = offset_elem * dtype.itemsize
                while rem > 0:
                    chunk = fh.read(min(rem, 16 * 1024 * 1024))
                    if not chunk:
                        return np.empty(0, dtype=dtype)
                    rem -= len(chunk)
            k = min(total - offset_elem, n_elem)
            if k <= 0:
                return np.empty(0, dtype=dtype)
            raw = fh.read(k * dtype.itemsize)
            return np.frombuffer(raw, dtype=dtype).copy()

    # Check metadata_json event_class first
    with zipfile.ZipFile(path, "r") as zf:
        if "metadata_json.npy" in zf.namelist():
            with zf.open("metadata_json.npy", "r") as fh:
                arr = np.load(fh, allow_pickle=False)
                if arr.size:
                    raw_m = arr.item() if arr.ndim == 0 else arr[0]
                    meta = json.loads(str(raw_m))
                    ev_cls = str(meta.get("event_class", "") or "")
                    if ev_cls not in ALLOWED_META_EVENT_CLASSES:
                        return None

        # For moderate shards (<= 200 MB), load full arrays so we can cleanly select a non-zero-span contiguous block
        if path.stat().st_size <= 200_000_000:
            with np.load(path, allow_pickle=False) as z:
                t_raw = np.asarray(z["time"], dtype=np.float64)
                if len(t_raw) < 20:
                    return None
                order = None if bool(np.all(t_raw[:-1] <= t_raw[1:])) else np.argsort(t_raw, kind="stable")
                t_sorted = t_raw if order is None else t_raw[order]
                if float(t_sorted[-1] - t_sorted[0]) <= 0.0:
                    return None
                # Select contiguous block of size max_events ensuring positive temporal span
                if len(t_sorted) <= max_events:
                    lo, hi = 0, len(t_sorted)
                else:
                    # Skip giant initial static seed graph at t == t_sorted[0] if first max_events have zero span
                    lo = 0
                    if float(t_sorted[max_events - 1] - t_sorted[0]) <= 0.0:
                        first_pos = int(np.searchsorted(t_sorted, t_sorted[0], side="right"))
                        lo = max(0, min(first_pos - 1000, len(t_sorted) - max_events))
                    hi = lo + max_events
                t = t_sorted[lo:hi].copy()
                has_csr = ("event_ptr" in z.files) and (z["event_ptr"].size > 1) and ("src" not in z.files or len(z["src"]) == 0)
                if has_csr:
                    ep = np.asarray(z["event_ptr"], dtype=np.int64)
                    en = np.asarray(z["event_nodes"], dtype=np.int64)
                    if order is None:
                        sub_ep = ep[lo : hi + 1]
                        flat_raw = en[sub_ep[0] : sub_ep[-1]]
                        ptr = (sub_ep - sub_ep[0]).copy()
                    else:
                        sel = order[lo:hi]
                        sizes = np.diff(ep)[sel]
                        flat_raw = np.concatenate([en[ep[i] : ep[i + 1]] for i in sel])
                        ptr = np.empty(len(sizes) + 1, dtype=np.int64)
                        ptr[0] = 0
                        np.cumsum(sizes, out=ptr[1:])
                else:
                    s_all = np.asarray(z["src"], dtype=np.int64)
                    d_all = np.asarray(z["dst"], dtype=np.int64)
                    if order is not None:
                        s_sub = s_all[order[lo:hi]]
                        d_sub = d_all[order[lo:hi]]
                    else:
                        s_sub = s_all[lo:hi]
                        d_sub = d_all[lo:hi]
                    valid = s_sub != d_sub
                    t, s_sub, d_sub = t[valid], s_sub[valid], d_sub[valid]
                    if len(t) < 20 or float(t[-1] - t[0]) <= 0.0:
                        return None
                    ptr = np.arange(0, 2 * len(t) + 1, 2, dtype=np.int64)
                    flat_raw = np.empty(2 * len(t), dtype=np.int64)
                    flat_raw[0::2] = s_sub
                    flat_raw[1::2] = d_sub
                _, flat_compact = np.unique(flat_raw, return_inverse=True)
                n_act = int(flat_compact.max()) + 1 if len(flat_compact) else 0
                mu = float(compute_mu(t, ptr, flat_compact.astype(np.int64)))
                return {"time": t, "ptr": ptr, "flat": flat_compact.astype(np.int64), "n": n_act, "mu": mu}

        # Huge shards (> 200 MB): stream leading prefix directly in O(max_events) memory
        t_raw = _read_npy_prefix(zf, "time.npy", max_events)
        if t_raw is None or len(t_raw) < 20:
            return None
        t = t_raw.astype(np.float64, copy=False)
        order = np.argsort(t, kind="stable") if not bool(np.all(t[:-1] <= t[1:])) else None
        if order is not None:
            t = t[order]
        if float(t[-1] - t[0]) <= 0.0:
            return None

        ep_probe = _read_npy_prefix(zf, "event_ptr.npy", min(len(t) + 1, max_events + 1))
        src_probe = _read_npy_prefix(zf, "src.npy", len(t))
        has_csr = (ep_probe is not None) and (len(ep_probe) > 1) and (src_probe is None or len(src_probe) == 0)
        if has_csr:
            ep = ep_probe.astype(np.int64, copy=False)
            n_inc = int(ep[-1])
            en = _read_npy_prefix(zf, "event_nodes.npy", n_inc)
            if en is None or len(en) < n_inc:
                return None
            en = en.astype(np.int64, copy=False)
            if order is not None:
                new_flat = np.concatenate([en[ep[i] : ep[i + 1]] for i in order])
                sizes = np.diff(ep)[order]
                ptr = np.empty(len(sizes) + 1, dtype=np.int64)
                ptr[0] = 0
                np.cumsum(sizes, out=ptr[1:])
                flat = new_flat
            else:
                ptr = ep
                flat = en
        else:
            dst_probe = _read_npy_prefix(zf, "dst.npy", len(t))
            if src_probe is None or dst_probe is None or len(src_probe) < len(t):
                return None
            s = src_probe[: len(t)].astype(np.int64, copy=False)
            d = dst_probe[: len(t)].astype(np.int64, copy=False)
            if order is not None:
                s = s[order]
                d = d[order]
            valid = s != d
            t, s, d = t[valid], s[valid], d[valid]
            if len(t) < 20:
                return None
            ptr = np.arange(0, 2 * len(t) + 1, 2, dtype=np.int64)
            flat = np.empty(2 * len(t), dtype=np.int64)
            flat[0::2] = s
            flat[1::2] = d

        _, flat_compact = np.unique(flat, return_inverse=True)
        n_act = int(flat_compact.max()) + 1 if len(flat_compact) else 0
        mu = float(compute_mu(t, ptr, flat_compact.astype(np.int64)))
        return {"time": t, "ptr": ptr, "flat": flat_compact.astype(np.int64), "n": n_act, "mu": mu}
