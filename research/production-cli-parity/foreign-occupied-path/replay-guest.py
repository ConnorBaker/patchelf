"""Run the BE ELFv2 dynamic-loader and process-entry controls with supplied binaries."""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
for name in ("qemu", "loader", "fixture", "provider", "candidate", "oracle"):
    p.add_argument("--" + name, required=True, type=Path)
args = p.parse_args()
qemu, loader, fixture, provider, candidate, oracle = [v.resolve() for v in vars(args).values()]
digest = lambda file: hashlib.sha256(file.read_bytes()).hexdigest()
env = dict(os.environ)
for key in ("LD_LIBRARY_PATH", "LD_PRELOAD", "QEMU_SET_ENV", "QEMU_LD_PREFIX"):
    env.pop(key, None)
res = {"hashes": {k: digest(v) for k,v in vars(args).items()}, "cases": {}}
with tempfile.TemporaryDirectory(prefix="ppc64-guest-") as name:
    wd = Path(name)
    def run(key, cmd, expected):
        result = subprocess.run(cmd, cwd=wd, env=env, capture_output=True, timeout=8)
        res["cases"][key] = {"code": result.returncode,
                             "stdout": os.fsdecode(result.stdout), "stderr": os.fsdecode(result.stderr)}
        if result.returncode != expected:
            raise ValueError((key, result.returncode, expected, result.stderr))
        return result.stdout
    rpath = subprocess.check_output([oracle, "--print-rpath", fixture]).rstrip(b"\n")
    assert rpath and fixture.read_bytes().count(rpath) == 1
    broken = wd / "invalid"
    broken.write_bytes(fixture.read_bytes().replace(rpath, b'\xff' + rpath[1:]))
    broken.chmod(0o755)
    tail = wd / "tail"
    tail.mkdir()
    shutil.copyfile(provider, tail / "libtest.so")
    rel = subprocess.check_output([oracle, "--print-interpreter", fixture]).decode().strip()
    assert rel.startswith("/nix/store/") and ".." not in Path(rel).parts
    sysroot = wd / "sysroot"
    interp = sysroot / rel.lstrip("/")
    interp.parent.mkdir(parents=True)
    shutil.copy2(loader, interp)
    entry = wd / "entry"
    body = bytearray(broken.read_bytes())
    assert body[0x380:0x390].hex() == "4e800020000000000000000000000000"
    body[0x380:0x390] = bytes.fromhex("380000013860002a4400000200000000")
    entry.write_bytes(body)
    entry.chmod(0o755)
    run("original_dependency", [qemu,loader,"--list",fixture], 127)
    run("invalid_dependency", [qemu,loader,"--list",broken], 127)
    run("entry_before", [qemu,"-L",sysroot,entry], 127)
    for role, source in [("original_entry",broken), ("exit42",entry)]:
        for kind, tool in [("candidate",candidate), ("oracle",oracle)]:
            out = wd / (role + '-' + kind)
            run(role + '-' + kind + '-edit', [tool,"--add-rpath","tail","--output",out,source],0)
            path = run(role + '-' + kind + '-path', [oracle,"--print-rpath",out],0)
            assert path == b'\xff' + rpath[1:] + b':tail\n'
            listing = run(role + '-' + kind + '-providers', [qemu,loader,"--list",out],0)
            assert b'libtest.so => tail/libtest.so' in listing
            res["hashes"][out.name] = digest(out)
            if role == "exit42":
                run(role + '-' + kind + '-entry', [qemu,"-L",sysroot,out],42)
print(json.dumps(res,ensure_ascii=True,indent=2))
