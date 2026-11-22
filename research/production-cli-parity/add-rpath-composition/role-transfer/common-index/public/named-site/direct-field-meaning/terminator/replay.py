"""Replay on AArch64 Linux with glibc. Prints the JSON receipt on stdout."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import runpy
import struct
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
NATIVE = "446cd8c60972455cd3c6b8d9f7bec628ca6f44ae5629f371712cced8369d6f15"
ORIGINAL = "c2cd37cb7af3c41675941c66ae99e03cbce09187907b1aabd4713d6011bc51fb"
SENTINEL = b"existing destination"

def sha(data):
    return hashlib.sha256(data).hexdigest()

def run(argv, env=None):
    p = subprocess.run(argv, capture_output=True, text=True, env=env, timeout=60)
    return [p.returncode, p.stdout.strip(), p.stderr.strip()]

def replay(editor, lean, modules):
    assert sha(editor.read_bytes()) == NATIVE
    build = runpy.run_path(str(HERE.parent / "split_rows.py"))["build"]
    archive = HERE.parents[1] / "normal-native-8d616f014" / "three-fixtures.tar.gz"
    with tarfile.open(archive) as t:
        original = t.extractfile("source").read()
        provider = t.extractfile("libpkgdep.so").read()
    assert sha(original) == ORIGINAL
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    cases = {}
    probes = []
    with tempfile.TemporaryDirectory(prefix="patchelf-dynamic-stop-") as work:
        for cut, flags in [(184, 6)] + [(n, f) for n in (192, 200, 208) for f in (0, 2, 6)]:
            key = f"{cut}-{flags}"
            package = Path(work) / key
            package.mkdir()
            (package / "libpkgdep.so").write_bytes(provider)
            img = build(original, cut)
            struct.pack_into("<I", img, 64 + 4 * 56 + 4, flags)
            src, dest = package / "original.so", package / "ordinary.so"
            src.write_bytes(img)
            dest.write_bytes(SENTINEL)
            rc, _, err = run([editor, "--add-rpath", "x", "--output", dest, src])
            assert src.read_bytes() == img
            # The linked section and the mapped path row are on the same first page.
            idx = 0x40000 - cut + 2 * 16 + 8
            manual = bytearray(img)
            assert struct.unpack_from("<Q", manual, idx) == (65,)
            manual[idx] = 54
            (package / "field54.so").write_bytes(manual)
            if rc == 0:
                assert dest.read_bytes() == manual
            else:
                assert rc == 1 and dest.read_bytes() == SENTINEL
            moved = package.with_name(key + "-moved")
            package.rename(moved)
            files = ["original.so", "field54.so"] + (["ordinary.so"] if rc == 0 else [])
            observations = {}
            for name in files:
                f = moved / name
                probes.append((key, name, f))
                code = "import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).value())"
                observations[name] = {
                    "sha256": sha(f.read_bytes()),
                    "package_call": run([sys.executable, "-IS", "-c", code, f],
                                        env={"PATH": "/usr/bin:/bin"}),
                    "print_rpath": run([editor, "--print-rpath", f]),
                }
            if key == "200-6":
                (moved / "libpkgdep.so").rename(moved / "withdrawn")
                withdraw = run([sys.executable, "-IS", "-c", code, moved / "field54.so"],
                               env={"PATH": "/usr/bin:/bin"})
                assert withdraw[0] != 0 and "libpkgdep.so" in withdraw[2]
                observations["field54.so"]["withdrawal_failed"] = True
            cases[key] = {"ordinary": [rc, err], "destination_sha256": sha((moved / dest.name).read_bytes()),
                          "edited_offset": idx, "files": observations}
        paths = [entry[2] for entry in probes]
        rc, output, err = run([lean, "--run", HERE / "Probe.lean", *paths],
                              env=dict(os.environ, LEAN_PATH=str(modules)))
        if rc or err:
            raise RuntimeError((rc, output, err))
        for (key, name, _), line in zip(probes, output.splitlines(), strict=True):
            obs = json.loads(line)
            # Keep the ten real elections but share their identical readings when possible.
            readings = obs.pop("readings")
            assert [r.pop("page") for r in readings] == [
                p for p in (65536,32768,16384,8192,4096) for _ in range(2)]
            assert all(reading == readings[0] for reading in readings)
            obs["all_ten_elections"] = readings[0]
            cases[key]["files"][name]["lean"] = obs
    for key, row in cases.items():
        cut, flags = map(int, key.split("-"))
        assert (row["ordinary"][0] == 0) == (cut == 208 or (cut, flags) == (192, 6))
        for name, obs in row["files"].items():
            suffix = "" if name == "original.so" else ":x"
            assert obs["lean"]["named"] == ["$NRIGIN" + suffix]
            assert obs["print_rpath"] == [0, "$ORIGIN" + suffix, ""]
            assert obs["package_call"][:2] == ([-11, ""] if (cut, flags) == (192, 0) else [0, "37"])
            actual = obs["lean"]
            readable = cut == 208 or flags == 6
            assert (actual["all_ten_elections"]["rows"] == 12) == readable
            if readable:
                ls, ms = actual["strings"]["linked"], actual["strings"]["mapped"]
                assert ls == [[[1, "zibpkgdep.so"], [14, "$ORIGIN:x"], [29, "$XRIGIN" + suffix]]]
                assert ms == [[[1, "libpkgdep.so"], [14, "$ORIGIN:x"], [29, "$ORIGIN" + suffix]]]
            assert (actual["prepare"] == "ok") == (row["ordinary"][0] == 0)
    return {"runtime": NATIVE, "original": ORIGINAL, "direct_source": "859bb1fe1409403182829af70bd5a8609773a26c",
            "cases": cases}

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("editor", "lean", "modules"):
        ap.add_argument(arg, type=Path)
    args = ap.parse_args()
    print(json.dumps(replay(args.editor.resolve(), args.lean.resolve(), args.modules.resolve()),
                     indent=2, ensure_ascii=False))
