#!/usr/bin/env python3
"""Replay six source variants against recorded expectations; never execute ELF files.
Example: python3 replay-variants.py --fixture three-labels.elf --current-stage STAGE
  --lake /path/to/pinned/lake --cwd /path/to/mathlib --output-dir NEW_DIRECTORY
Add --historical-stage OLD_STAGE to check the previous implementation as well.
"""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys

FIXTURE_SHA256 = "2c292df6895e183723625e3d5622e5aab34df0a57d94269330a7c4ff087e655b"
CASES = ("flags0", "addr0", "wide", "extra", "moved-owner", "shorter")

def sha(data):
    return hashlib.sha256(data).hexdigest()

def describe(data):
    if data[:6] != b"\x7fELF\x02\x01":
        raise ValueError("expected ELF64 little-endian fixture/output")
    shoff = struct.unpack_from("<Q", data, 40)[0]
    stride, count = struct.unpack_from("<HH", data, 58)
    if stride != 64 or shoff + count * stride > len(data):
        raise ValueError("invalid complete section table")
    indices = [i for i in range(count) if struct.unpack_from("<I", data, shoff + 64*i + 4)[0] == 6]
    if len(indices) != 1:
        raise ValueError("expected one SHT_DYNAMIC")
    index = indices[0]
    row = struct.unpack_from("<IIQQQQIIQQ", data, shoff + 64*index)
    return dict(sha256=sha(data), index=index, flags=row[2], address=row[3], offset=row[4], size=row[5])

def variants(original):
    """The fixture hash fixes all source coordinates and the spare row identity."""
    description = describe(original)
    index = description["index"]
    shoff = struct.unpack_from("<Q", original, 40)[0]
    row = shoff + 64*index
    for name in CASES:
        data = bytearray(original)
        if name == "flags0":
            struct.pack_into("<Q", data, row+8, 0)
        elif name == "addr0":
            struct.pack_into("<Q", data, row+16, 0)
        elif name in ("wide", "extra", "shorter"):
            struct.pack_into("<Q", data, row+32, {"wide": 8192, "extra": 448, "shorter": 16}[name])
        else:
            other = shoff + 64*26
            data[row:row+64], data[other:other+64] = data[other:other+64], data[row:row+64]
            struct.pack_into("<Q", data, other+8, 0)
        yield name, bytes(data)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixture", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, default=Path(__file__).with_name("variants.json"))
    parser.add_argument("--current-stage", type=Path, required=True)
    parser.add_argument("--historical-stage", type=Path)
    parser.add_argument("--lake", default=shutil.which("lake") or "lake")
    parser.add_argument("--cwd", type=Path, required=True, help="SDK/dependency project used by lake env")
    parser.add_argument("--output-dir", type=Path, required=True, help="must not already exist")
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--timeout", type=float, default=180)
    args = parser.parse_args()
    original = args.fixture.read_bytes()
    if sha(original) != FIXTURE_SHA256:
        parser.error("base fixture SHA256 mismatch; no replay was started")
    records = json.loads(args.manifest.read_text())
    expected = {(r["case"], r["version"]): r for r in records}
    if len(expected) != len(records) or set(expected) != {(n,v) for n in CASES for v in ("current","previous")}:
        parser.error("manifest must contain exactly six unique cases for each version")
    sources = dict(variants(original))
    for name, data in sources.items():
        if any(describe(data) != expected[name, version]["source"] for version in ("current", "previous")):
            parser.error("reconstructed source differs from manifest: " + name)
    args.output_dir.mkdir(parents=True, exist_ok=False)
    root = args.output_dir.resolve()
    for name, data in sources.items():
        (root/(name+".elf")).write_bytes(data)
    stages = [("current", args.current_stage.resolve())]
    if args.historical_stage:
        stages.append(("previous", args.historical_stage.resolve()))
    def run(item):
        name, version, stage = item
        output = root/(version+"-"+name+".elf")
        command = [str(args.lake), "env", "lean", "--run", str(stage/"RunBacking.lean"),
                   str(root/(name+".elf")), str(output), "65536", "262176", "observed"]
        env = dict(os.environ, LEAN_PATH=str(stage/"imports"))
        for key in ("LD_PRELOAD", "LD_AUDIT", "LD_LIBRARY_PATH"):
            env.pop(key, None)
        result = dict(case=name, version=version, command=command,
                      runner_sha256=sha((stage/"RunBacking.lean").read_bytes()))
        try:
            proc = subprocess.run(command, cwd=args.cwd, env=env, capture_output=True,
                                  text=True, timeout=args.timeout)
            result.update(exit=proc.returncode, error=proc.stderr.strip(), stdout=proc.stdout,
                          source=describe(sources[name]), target=describe(output.read_bytes()) if output.exists() else None)
            want = expected[name, version]
            result["mismatches"] = [key for key in ("exit", "error", "source", "target") if result[key] != want[key]]
            if proc.stdout:
                result["mismatches"].append("unexpected stdout")
        except (subprocess.TimeoutExpired, OSError, ValueError, struct.error) as error:
            result.update(mismatches=[type(error).__name__], diagnostic=str(error))
        return result
    tasks = [(name, version, stage) for name in CASES for version, stage in stages]
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1,args.workers)) as executor:
        results = list(executor.map(run, tasks))
    report = dict(status="pass" if all(not r["mismatches"] for r in results) else "fail",
                  fixture_sha256=sha(original), manifest_sha256=sha(args.manifest.read_bytes()),
                  cwd=str(args.cwd.resolve()), results=results)
    with (root/"replay.json").open("x") as stream:
        json.dump(report, stream, indent=2)
        stream.write("\n")
    print(json.dumps(dict(status=report["status"], cases=len(results), report=str(root/"replay.json"))))
    return 0 if report["status"] == "pass" else 1

if __name__ == "__main__":
    sys.exit(main())
