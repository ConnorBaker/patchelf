"""Build the exact ELF, run the normal command, and read its activated PT_NOTE bytes."""
import argparse
import hashlib
import json
import os
import platform
import runpy
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
FIXTURE = "1392e3b13cc1d05fcb41642f1e17659d2953ad84:lean/tests/fixtures/page-tail/"
DIGEST = "0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def write(path, data):
    path.write_bytes(data)
    path.chmod(0o700)
    return path


def observe(path):
    return {name: json.loads(subprocess.check_output([sys.executable, "-IS", HERE/(name+".py"), path],
                                                      timeout=10)) for name in ("kernel", "opened")}


def originals(root, repo):
    for name in ("grow.py", "probe.s", "dynamic.ld"):
        (root/name).write_bytes(subprocess.check_output(["git", "show", FIXTURE+name], cwd=repo))
    seed, phoff = runpy.run_path(str(root/"grow.py"))["build"](root)
    assert sha(seed) == DIGEST and phoff == 64
    table, size, length = 0x600, 56, 0x804
    for case in ("note-rx", "note-rwx", "null-rx", "null-rwx", "cache-rx", "cache-rwx", "cache-backed"):
        out = bytearray(seed.ljust(length, b"\0"))
        out[table:table+2*size] = seed[phoff:phoff+2*size]
        struct.pack_into("<Q", out, 32, table)
        struct.pack_into("<H", out, 56, 3)
        struct.pack_into("<I", out, table+4, 7 if case.endswith("-rwx") else 5)
        struct.pack_into("<QQ", out, table+32, length if case.endswith("-backed") else 0x700, length)
        if case.startswith("cache"):
            raw = struct.pack("<III8sI", 6, 4, 0x63a86cb6, b"NixOS\0", 83)
        else:
            raw = struct.pack("<III4sI", 4, 4, 0x1234, b"PKG\0", 83)
        start = length-len(raw)
        struct.pack_into("<IIQQQQQQ", out, table+2*size, 0 if case.startswith("null") else 4, 4,
                         start, 0x400000+start, 0x400000+start, len(raw), len(raw), 4)
        out[start:] = raw
        yield case, write(root/case, out)


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("--repo", type=Path, required=True)
    a.add_argument("--sdk", type=Path, required=True, help="Lean 4.29.1 bin directory")
    a.add_argument("--native", action="append", default=[], metavar="LABEL=EXECUTABLE")
    a.add_argument("--lean-prefix", action="append", default=[], metavar="LABEL=PRODUCT_MODULE_ROOT")
    args = a.parse_args()
    assert platform.machine() == "aarch64" and os.sysconf("SC_PAGE_SIZE") == 4096
    runners = {}
    for spec in args.native:
        name, value = spec.split("=", 1)
        runners[name] = ([str(Path(value).resolve())], dict(os.environ))
    for spec in args.lean_prefix:
        name, value = spec.split("=", 1)
        runners[name] = ([args.sdk/"lean", "--run", HERE/"Outer.lean"],
                          dict(os.environ, LEAN_PATH=str(Path(value).resolve())))
    report = {}
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        for name, source in originals(root, args.repo):
            before = source.read_bytes()
            assert before[341:356] == b"/original/long\0"
            witness = write(root/"witness", before[:341]+b"Z\0"+before[343:])
            result = {"sourceSHA": sha(before), "observation": observe(source),
                      "witnessSHA": sha(witness.read_bytes()), "witnessObservation": observe(witness), "products": {}}
            assert result["observation"] == result["witnessObservation"]
            for label,(cmd,env) in runners.items():
                dest = write(root/"dest", b"sentinel")
                p = subprocess.run(cmd+["--force-rpath", "--set-rpath", "Z", "--output", dest, source],
                                   env=env, capture_output=True, text=True, timeout=45)
                rec = {"exit": p.returncode, "out": sha(dest.read_bytes()), "stderr": p.stderr, "stdout": p.stdout}
                if p.returncode:
                    assert dest.read_bytes() == b"sentinel"
                else:
                    rec["observation"] = observe(dest)
                    assert "(RPATH)" in subprocess.check_output(["readelf", "-dW", dest],text=True)
                    assert "Library rpath: [Z]" in subprocess.check_output(["readelf", "-dW", dest],text=True)
                if label in dict(s.split("=",1) for s in args.lean_prefix):
                    rec["stages"] = subprocess.check_output([args.sdk/"lean","--run",HERE/"Stages.lean",source,witness],
                        env=env,text=True,timeout=45).splitlines()
                result["products"][label] = rec
                assert source.read_bytes() == before
            report[name] = result
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
