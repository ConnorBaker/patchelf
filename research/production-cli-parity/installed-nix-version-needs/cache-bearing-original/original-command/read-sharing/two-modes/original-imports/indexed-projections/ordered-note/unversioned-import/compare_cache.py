"""Exercise the two path modes with the pinned upstream and Lean native editors."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import struct
import shutil
import sys
import tempfile

from replay import build

UPSTREAM = "2b4b49d36b62690860414dd127f567be4f1f3208"
LEAN_EDITOR = "3c28a4889355e318c6c6ce2c9ed8bd245cb71192e475d34278cb7f28d50fa3da"

def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def inspected(path, provider=None):
    def table(flag):
        return subprocess.check_output(["readelf", flag, path], text=True)
    dynamic = table("-dW")
    assert "(VERSYM)" not in dynamic and "libprovider.so" in dynamic
    tag, = [line.split("(", 1)[1].split(")", 1)[0] for line in dynamic.splitlines()
            if "(RPATH)" in line or "(RUNPATH)" in line]
    pathline, = [line for line in dynamic.splitlines() if f"({tag})" in line]
    search = pathline.rsplit("[",1)[1].split("]",1)[0]
    # Locate the code of the dependency's exported function in the fresh Linux process.
    # Equal bytes in a different directory can otherwise produce the identical value.
    if provider is None:
        provider = path.parent / "libprovider.so"
    code = """
import ctypes
import os
import sys
library = ctypes.CDLL(sys.argv[1], mode=os.RTLD_LAZY)
address = ctypes.cast(library.package_value, ctypes.c_void_p).value
with open("/proc/self/maps") as mappings:
    for line in mappings:
        fields = line.split(None, 5)
        low, high = (int(value, 16) for value in fields[0].split("-"))
        if low <= address < high:
            assert os.path.samefile(fields[5].rstrip(), sys.argv[2]), fields[5]
            break
    else:
        raise AssertionError("no mapped provider for the resolved symbol")
print(library.result())
"""
    value = int(subprocess.check_output([sys.executable, "-c", code, path.resolve(), provider.resolve()],
                                        cwd=path.parent, text=True))
    assert value == 42
    return {"tag": tag, "path": search, "cache": ".note.nixos.ldcache" in table("-nW"),
            "native": value, "size": path.stat().st_size, "sha256": digest(path)}

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--lean-editor", required=True, type=Path)
    parser.add_argument("--fixtures", type=Path, help="New destination for the five plain-fitting replay inputs")
    args = parser.parse_args()
    assert digest(args.lean_editor) == LEAN_EDITOR
    with tempfile.TemporaryDirectory(prefix="unversioned-cache-") as tmp:
        work = Path(tmp)
        for name in ["patchelf.cc", "patchelf.h", "elf.h"]:
            (work/name).write_bytes(subprocess.check_output(
                ["git", "-C", args.repo, "show", f"{UPSTREAM}:src/{name}"]))
        subprocess.run(["c++", "-std=c++17", "-O1", "patchelf.cc", "-o", "upstream"], cwd=work, check=True)
        editors = {"upstream": work/"upstream", "lean": args.lean_editor.resolve()}
        source = build(work)
        report = {"upstream": UPSTREAM, "lean": LEAN_EDITOR, "source": inspected(source), "cases": {}}
        for producer, editor in editors.items():
            cached = work/(producer+"-cached.so")
            subprocess.run([editor, "--build-resolution-cache", "--output", cached, source], cwd=work, check=True)
            original = inspected(cached)
            assert original["cache"]
            report["cases"][producer] = {"original": original}
            for consumer, setter in editors.items():
                for force, tag in [(False, "RUNPATH"), (True, "RPATH")]:
                    dest = work/(producer+"-"+consumer+"-"+tag+".so")
                    flags = ["--force-rpath"] if force else []
                    subprocess.run([setter, *flags, "--set-rpath", ".", "--output", dest, cached], cwd=work, check=True)
                    result = inspected(dest)
                    assert (result["path"], result["tag"], result["cache"]) == (".", tag, False)
                    assert digest(cached) == original["sha256"]
                    report["cases"][producer][consumer+"_"+tag] = result
            phoff, shoff = struct.unpack_from("<QQ", cached.read_bytes(), 32)
            phsize, phcount, shsize, shcount = struct.unpack_from("<4H", cached.read_bytes(), 54)
            for tag in ["RUNPATH", "RPATH"]:
                a = (work/(producer+"-upstream-"+tag+".so")).read_bytes()
                b = (work/(producer+"-lean-"+tag+".so")).read_bytes()
                assert len(a) == len(b)
                diff = [i for i,(x,y) in enumerate(zip(a,b)) if x != y]
                pht = [i for i in diff if phoff <= i < phoff + phcount * phsize]
                sht = [i for i in diff if shoff <= i < shoff + shcount * shsize]
                def program_rows(data):
                    base, = struct.unpack_from("<Q", data, 32)
                    stride, count = struct.unpack_from("<HH", data, 54)
                    return [struct.unpack_from("<II6Q", data, base+stride*i) for i in range(count)]
                left, right = program_rows(a), program_rows(b)
                changed = [{"index": i, "upstream_type": u[0], "lean_type": v[0]}
                           for i,(u,v) in enumerate(zip(left,right)) if u != v]
                report["cases"][producer][tag+"_differences"] = {
                    "same_program_row_multiset": sorted(left) == sorted(right),
                    "changed_active_program_rows": changed,
                    "changed_bytes": len(diff), "in_original_pht": len(pht), "in_original_sht": len(sht),
                    "first_offsets": diff[:16]}
        if args.fixtures:
            args.fixtures.mkdir()
            for src, dst in [("libprovider.so", "libprovider.so"), ("libconsumer.so", "libconsumer.so"),
                             ("lean-cached.so", "cached-consumer.so"), ("lean-lean-RUNPATH.so", "ordinary.so"),
                             ("lean-lean-RPATH.so", "forced.so")]:
                shutil.copyfile(work/src, args.fixtures/dst)
        print(json.dumps(report, indent=2))
