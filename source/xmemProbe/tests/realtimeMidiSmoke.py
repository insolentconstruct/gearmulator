#!/usr/bin/env python3
"""Check Start/F8/Stop delivery to DSP1's input queue on a patched r3nn probe."""
import argparse
import json
import os
from pathlib import Path
import struct
import subprocess

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--runner", type=Path, required=True)
p.add_argument("--firmware-dir", type=Path, required=True)
p.add_argument("--out", type=Path, required=True)
a = p.parse_args()
out = a.out.resolve()
out.mkdir(parents=True, exist_ok=False)
prefix = out / "clock"
command = [str(a.runner.resolve()), "pc_coverage", "--out", str(prefix), "--preset", "1:0", "--no-cc",
           "--settled", "--track-a", "32:800:1824", "--slot", "5120", "--first-slot", "3600",
           "--multi-part", "0", "--observe", "115:65:0", "--param", "115:65:0",
           "--realtime", "start@6900", "--midi-clock", "6900:10:12", "--realtime", "stop@7040"]
with prefix.with_suffix(".log").open("wb") as log:
    subprocess.run(command, cwd=a.firmware_dir.resolve(), env={**os.environ, "AVTI_PARAM_TRACE": "1",
                   "AVTI_OFFLINE_FRAME_FENCE": "1"}, stdout=log, stderr=subprocess.STDOUT, check=True, timeout=900)
log_text = prefix.with_suffix(".log").read_text(errors="replace")
if "sample backstop fired" in log_text:
    raise RuntimeError("incomplete scenario")
sent = [line for line in log_text.splitlines() if line.startswith("realtime_sent_cb=")]
expected_sent = ["realtime_sent_cb=6900,250"] + [f"realtime_sent_cb={6900+i*10},248" for i in range(12)] + ["realtime_sent_cb=7040,252"]
if sent != expected_sent:
    raise RuntimeError("incorrect callback schedule or status order")
received = []
record = struct.Struct("<7I")
with Path(str(prefix) + ".dsp1.data").open("rb") as stream:
    for block in iter(lambda: stream.read(record.size * 65536), b""):
        for lo, hi, pc, area, address, value, flags in record.iter_unpack(block):
            # Peripheral reads are outside the data tracer. Observe the input
            # queue writer instead; these values encode public MIDI statuses.
            if area == 1 and pc == 0x52386 and flags & 1 and value in ((0xfa << 16) | 65535, (0xf8 << 16) | 65535, (0xfc << 16) | 65535):
                received.append(value >> 16)
if received != [250] + [248] * 12 + [252]:
    raise RuntimeError(f"incorrect DSP receive sequence: {received}")
meta = dict(line.split("=", 1) for line in Path(str(prefix) + ".dsp1.data.meta").read_text().splitlines() if "=" in line)
if meta.get("dropped") != "0" or meta.get("target_delivered") != "1" or "end_cb" not in meta:
    raise RuntimeError("unqualified or incomplete trace")
result = dict(command=command, sent=sent, dsp_received_statuses=received)
(out / "results.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
