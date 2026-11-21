"""Replay the independent publication read on the pinned AArch64 Bash and two editors."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BASH = "7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519"
NATIVE = "24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768"
CPP = "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
REQUEST = "$ORIGIN/../lib"
SENTINEL = b"untouched destination\n"
CHANGED = "patchelf: search-path edit changes an OS-specific program payload"
OUTSIDE = "patchelf: OS-specific program payload outside file"
PROGRAM = struct.Struct("<IIQQQQQQ")
ROW = struct.Struct("<QQ")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def programs(original):
    base, = struct.unpack_from("<Q", original, 32)
    stride, count = struct.unpack_from("<HH", original, 54)
    assert stride == PROGRAM.size
    slots = list(range(base, base + stride * count, stride))
    return [(p, PROGRAM.unpack_from(original, p)) for p in slots]


def payloads(data):
    selected = []
    for _, (kind, _, pos, _, _, length, _, _) in programs(data):
        if 0x60000000 <= kind <= 0x6fffffff and kind not in (0x6474e551, 0x6474e552):
            selected.append({"kind": kind, "pos": pos, "length": length,
                             "hash": sha(data[pos:pos + length]) if pos + length <= len(data) else None})
    return selected


def fixture(original, length, delta):
    slots, rows = zip(*programs(original))
    first_note, second_note = [i for i, r in enumerate(rows) if r[0] == 4]
    assert first_note < second_note
    dynamic, = [r for r in rows if r[0] == 2]
    dynamic_rows = range(dynamic[2], dynamic[2] + dynamic[5], ROW.size)
    tag_at, = [p for p in dynamic_rows if ROW.unpack_from(original, p)[0] == 29]
    location = (tag_at if length else len(original)) + delta
    address = dynamic[3] + location - dynamic[2] if length else location
    mutated = bytearray(original)
    PROGRAM.pack_into(mutated, slots[second_note], 0x60000ABC, 4, location, address, address, length, length, 1)
    # The program header edits only antecedent metadata. Both copies retain their original path.
    return bytes(mutated), tag_at, location


def trace(script, native, original, destination, tmp, env):
    script_path = tmp / "trace.gdb"
    event_path = tmp / "events.json"
    script_path.write_text(
        "set pagination off\nset confirm off\nset debuginfod enabled off\nset disable-randomization off\n"
        f"python\nTRACE_OUTPUT={str(event_path)!r}\nend\nsource {script}\nrun\n"
    )
    command = ["gdb", "-q", "-batch", "-x", str(script_path), "--args", str(native),
               "--force-rpath", "--set-rpath", REQUEST, "--output", str(destination), str(original)]
    result = subprocess.run(command, env=env, capture_output=True, text=True, check=True)
    return json.loads(event_path.read_text()), result.stdout + result.stderr


def inspect(events, before, candidate, success):
    def single(name, event):
        result, = [e for e in events if e["event"] == event and e["name"] == name]
        return result

    assert len(events) == 28
    assert not any(e["name"] in {"ordinaryBody", "flagPathResult", "storedFallback", "shortenedFallback"} for e in events)
    assert single("storedMode", "enter")["byteArgs"]["0"]["sha256"] == sha(before)
    assert single("storedMode", "enter")["byteArgs"]["1"]["hex"] == REQUEST.encode().hex()
    chosen = single("fittedWriter", "return")["result"]["bytes"]
    assert chosen["sha256"] == sha(candidate)
    assert single("finish", "enter")["byteArgs"]["4"] == chosen
    checks = [e["result"]["tag"] for e in events if e["event"] == "return" and e["name"] == "check"]
    assert checks == [0, 0, 1]
    for name in ["finish", "chooseSet", "occurrenceCheck", "storedMode", "restore", "preferred"]:
        assert single(name, "return")["result"]["bytes"] == chosen
    for name in ["publishPathOrNeeded", "publishFlagFile"]:
        assert single(name, "enter")["byteArgs"]["4"] == chosen
    for name in ["publishPathOrNeeded", "publishFlagFile", "flagFile"]:
        assert single(name, "return")["result"]["tag"] == (0 if success else 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", required=True, type=Path, help="027b executable or zstd archive")
    parser.add_argument("--upstream", required=True, type=Path, help="2b4b49d reference executable")
    parser.add_argument("--bash", required=True, type=Path)
    parser.add_argument("--verify-join", type=Path, help="VerifyJoin.lean on a matching LEAN_PATH, with the pinned SDK first on PATH")
    parser.add_argument("--report", type=Path, help="optionally write the verified trace as gzip JSON")
    args = parser.parse_args()
    upstream = args.upstream.resolve()
    before = args.bash.read_bytes()
    assert sha(before) == BASH and sha(upstream.read_bytes()) == CPP
    script = HERE.parent / "ingress" / "trace.py"
    env = {k: v for k, v in os.environ.items() if k not in ("PATCHELF_DEBUG", "LD_PRELOAD")}
    with tempfile.TemporaryDirectory(prefix="patchelf-payload-review-") as scratch:
        tmp = Path(scratch)
        package = args.native.resolve()
        if package.suffix == ".zst":
            native = tmp / "native"
            with native.open("wb") as f:
                subprocess.run(["zstd", "-dc", str(package)], stdout=f, check=True)
            native.chmod(0o700)
        else:
            native = package
        assert sha(native.read_bytes()) == NATIVE
        cases = []
        for length, delta, diagnostic in [(1, 0, CHANGED), (1, 1, ""), (0, 0, ""), (0, 1, OUTSIDE)]:
            success = not diagnostic
            source, tag, location = fixture(before, length, delta)
            assert tag == 1043128
            original, cpp, dest = (tmp / f"{x}-{length}-{delta}" for x in ["original", "upstream", "native"])
            original.write_bytes(source)
            dest.write_bytes(SENTINEL)
            cmd = ["--force-rpath", "--set-rpath", REQUEST, "--output"]
            subprocess.run([str(upstream), *cmd, str(cpp), str(original)], check=True, env=env)
            output = cpp.read_bytes()
            assert struct.unpack_from("<Q", output, tag) == (15,)
            originals, outputs = payloads(source), payloads(output)
            assert len(originals) == len(outputs) == 2
            new_watch, eh_frame = outputs
            old_watch, old_eh = originals
            assert eh_frame == old_eh and eh_frame["kind"] == 0x6474e550 and eh_frame["hash"] is not None
            assert old_watch["kind"] == new_watch["kind"] == 0x60000abc
            assert old_watch["pos"] == new_watch["pos"] == location
            assert old_watch["length"] == new_watch["length"] == length
            assert success == (new_watch["hash"] is not None and originals == outputs)
            if length:
                assert output[location] == (15 if delta == 0 else 0)
            events, log = trace(script, native, original, dest, tmp, env)
            inspect(events, source, output, success)
            assert dest.read_bytes() == (output if success else SENTINEL)
            assert all((reason in log) == (reason == diagnostic) for reason in (CHANGED, OUTSIDE))
            assert original.read_bytes() == source
            actual = subprocess.run([str(native), *cmd, str(dest), str(original)], env=env, capture_output=True)
            assert actual.returncode == (0 if success else 1)
            assert actual.stderr.decode().strip() == diagnostic
            assert dest.read_bytes() == (output if success else SENTINEL) and original.read_bytes() == source
            if args.verify_join:
                joined = tmp / "joined-output"
                joined.write_bytes(SENTINEL)
                subprocess.run(["lean", "--run", str(args.verify_join.resolve()), str(original), REQUEST,
                                str(joined)], env=env, check=True)
                assert joined.read_bytes() == output and original.read_bytes() == source
            cases.append({"original_sha256": sha(source), "candidate_sha256": sha(output), "tag": tag,
                          "payload": location, "length": length,
                          "original_observed_hex": source[location:location+length].hex(),
                          "candidate_observed_hex": output[location:location+length].hex(),
                          "normal_exit": actual.returncode, "diagnostic": actual.stderr.decode().strip(),
                          "original_os_rows": originals, "candidate_os_rows": outputs,
                          "destination_sha256": sha(dest.read_bytes()), "events": events})
        assert args.bash.read_bytes() == before
        record = {"native_source": "027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6",
                  "upstream_source": "2b4b49d36b62690860414dd127f567be4f1f3208",
                  "bash_sha256": BASH, "native_sha256": NATIVE, "upstream_sha256": CPP,
                  "trace_source_sha256": sha(script.read_bytes()), "request_hex": REQUEST.encode().hex(),
                  "sentinel_hex": SENTINEL.hex(), "cases": cases}
        if args.report:
            args.report.write_bytes(gzip.compress(json.dumps(record, indent=2).encode(), mtime=0))
        for case in cases:
            print(case["payload"], case["original_observed_hex"], case["candidate_observed_hex"], case["normal_exit"], case["candidate_sha256"])


if __name__ == "__main__":
    main()
