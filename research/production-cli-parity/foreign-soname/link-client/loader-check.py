"""Test loaded-object identity by name on the outputs of check.py using the ARM loader."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

p = argparse.ArgumentParser()
for name in ("files", "record", "glibc", "tools", "qemu", "work"):
    p.add_argument("--" + name, type=Path, required=True)
a = p.parse_args()
a.work.mkdir()
a.work = a.work.resolve()
tool = a.tools.resolve() / "usr/bin"
lib = a.glibc.resolve()
env = dict(os.environ, LD_LIBRARY_PATH=str(a.tools.resolve() / "usr/lib/aarch64-linux-gnu"))
def build(name, *args):
    subprocess.run([tool/("arm-linux-gnueabihf-"+name), *args], env=env, check=True, cwd=a.work)
build("as", Path(__file__).with_name("lookup-arm.s").resolve(), "-o", "client.o")
build("ld","-rpath-link",lib,"--dynamic-linker","/lib/ld-linux-armhf.so.3","-o","client","client.o",lib/"libc.so.6")
loader = lib/"ld-linux-armhf.so.3"
digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
previous = json.loads(a.record.read_bytes())
rows = {}
names = ["libz.so.1", "zlibVersion", "libz-0123456789abcdef.so.1"]
for source, case in previous["cases"].items():
    targets = [a.files/(source+".so")] + [
        a.files/(source+"-"+key.replace(" ","-",1)+".so")
        for key, edit in case["requests"].items() if edit["status"] == 0]
    for target in targets:
        obs = {}
        for name in names:
            r = subprocess.run([a.qemu, loader, "--library-path", lib, a.work/"client", target.resolve(), name],
                               capture_output=True, cwd=a.work)
            obs[name] = dict(status=r.returncode,version=r.stdout.decode(errors="backslashreplace"),
                             stderr=r.stderr.decode(errors="backslashreplace").strip())
        rows[target.name] = dict(file=digest(target),lookups=obs)
print(json.dumps(dict(editor=previous["editor"],upstream=previous["upstream"],loader=digest(loader),
                      libc=digest(lib/"libc.so.6"),qemu=digest(a.qemu),client=digest(a.work/"client"),cases=rows),indent=2))
