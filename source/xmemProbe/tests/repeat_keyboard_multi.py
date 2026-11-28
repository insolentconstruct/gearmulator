#!/usr/bin/env python3
"""Repeat the keyboard-link Multi oracle arm; firmware and runner stay external.

Needs the r3nn keyboard-link patch stack and AVTI_OFFLINE_FRAME_FENCE support.
Artifacts are written under --out; use disposable build storage for large traces.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runner", type=Path, required=True)
    parser.add_argument("--firmware-dir", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--single", action="store_true", help="Single-mode control")
    parser.add_argument("--unfenced", action="store_true", help="negative control; do not require repeatability")
    args = parser.parse_args()
    runner, firmware, out = args.runner.resolve(), args.firmware_dir.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    env = {**os.environ, "AVTI_PARAM_TRACE": "1"}
    env.pop("AVTI_OFFLINE_FRAME_FENCE", None)
    if not args.unfenced:
        env["AVTI_OFFLINE_FRAME_FENCE"] = "1"
    rows = []
    for take in range(3):
        prefix = out / f"take-{take}"
        command = [str(runner), "pc_coverage", "--out", str(prefix), "--preset", "1:0",
                   "--no-cc", "--settled", "--track-a", "32:800:1824", "--slot", "5120",
                   "--first-slot", "3600", "--multi-part", "0", "--kbd-pair", "24:96@96",
                   "--kbd-pair", "24:20@400", "--observe", "115:65:0", "--param", "115:65:0"]
        if args.single:
            first = command.index("--first-slot")
            del command[first:first + 4]
            command[-3:] = ["115:62:0", "--param", "115:62:64"]
        with prefix.with_suffix(".log").open("wb") as log:
            subprocess.run(command, cwd=firmware, env=env, stdout=log, stderr=subprocess.STDOUT,
                           timeout=900, check=True)
        log_text = prefix.with_suffix(".log").read_text(errors="replace")
        if "sample backstop fired" in log_text:
            raise RuntimeError("runner stopped before the schedule completed")
        if not args.unfenced and "offline_frame_fence=1" not in log_text:
            raise RuntimeError("runner did not activate the requested frame fence")
        meta = dict(line.split("=", 1) for line in Path(str(prefix) + ".dsp1.data.meta").read_text().splitlines() if "=" in line)
        for key, value in (("dropped", "0"), ("setup_verified", "1"), ("target_delivered", "1"),
                           ("kbd_pairs_sent", "2"), ("kbd_pairs_pending", "0")):
            if meta.get(key) != value:
                raise RuntimeError(f"incomplete arm: {key}={meta.get(key)}")
        if "end_cb" not in meta:
            raise RuntimeError("schedule did not reach Track-A END")
        queue = hashlib.sha256()
        queue_values = []
        decoder = None
        count = 0
        record = struct.Struct("<7I")
        with Path(str(prefix) + ".dsp1.data").open("rb") as stream:
            for block in iter(lambda: stream.read(record.size * 65536), b""):
                for lo, hi, pc, area, address, value, flags in record.iter_unpack(block):
                    if pc == 0x51a12 and area == 1 and address == (0x480cf if args.single else 0x480d5) and flags & 1 and decoder is None:
                        if value != (64 << 16 if args.single else 0):
                            raise RuntimeError("target decoder stored the wrong value")
                        decoder = hi << 32 | lo
                    if pc == 0x523be and flags & 1:
                        queue.update(struct.pack("<I", value))
                        queue_values.append(value)
                        count += 1
        if decoder is None or count < 8:
            raise RuntimeError("arm did not deliver the target and keyboard queue groups")
        if count % 4 and not args.single:
            raise RuntimeError("partial host queue group")
        notes = []
        for index in range(0, count - 3, 4):
            group = queue_values[index:index + 4]
            kind = (group[0] >> 16) & 15
            if kind in (8, 9):
                notes.append((kind, group[1] >> 16, group[2] >> 16, group[3] >> 16))
        if notes != [(9, 144, 60, 91), (8, 128, 60, 127)]:
            raise RuntimeError("missing, reordered or incorrect keyboard note groups")
        rows.append(dict(command=command, decoder_sequence=decoder, queue_words=count,
                         queue_sha256=queue.hexdigest(), wav_sha256=digest(prefix.with_suffix(".wav"))))
    result = dict(runner_sha256=digest(runner), fenced=not args.unfenced, runs=rows)
    (out / "results.json").write_text(json.dumps(result, indent=2) + "\n")
    if not args.unfenced:
        for key in ("decoder_sequence", "queue_words", "queue_sha256", "wav_sha256"):
            if len({row[key] for row in rows}) != 1:
                raise RuntimeError(f"non-reproducible {key}; see results.json")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
