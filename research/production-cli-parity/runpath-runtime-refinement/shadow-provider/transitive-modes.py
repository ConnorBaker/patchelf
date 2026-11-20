"""Separate section and runtime path modes with a pathless dependent library."""
import argparse
import hashlib
import json
import runpy
import shutil
import struct
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
for key in ("sorted_aa", "providers", "directory", "qemu", "sysroot"):
    parser.add_argument(key, type=Path)
parser.add_argument("editors", nargs="+", type=Path)
args = parser.parse_args()
work = args.directory.resolve()
work.mkdir(exist_ok=False)
env = {"PATH": "/usr/bin:/bin", "LANG": "C"}
for subdir in ("a", "override"):
    target = work / subdir
    target.mkdir()
    for lib in (args.providers / subdir).glob("*.so"):
        shutil.copy2(lib, target / lib.name)
origins = runpy.run_path(str(Path(__file__).with_name("read-origins.py")))["origins"]
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def observe(file):
    meaning = origins(file, include_modes=True)
    worlds = []
    for env_args in ([], ["-E", "LD_LIBRARY_PATH=" + str(work / "override")]):
        proc = subprocess.run([args.qemu, "-L", args.sysroot, *env_args, file],
                              cwd="/", env=env, capture_output=True, timeout=30)
        worlds.append(proc.returncode)
    return dict(file=sha(file), section=[meaning["section_mode"], meaning["section_text"]],
                runtime=[meaning["runtime_mode"], meaning["runtime_text"]], worlds=worlds)
records = {}
providers = {str(p.relative_to(work)): sha(p) for p in work.glob("*/*.so")}
for nominal in (15,29):
    for mapped in (15,29):
        source = work / f"source-{nominal}-{mapped}"
        raw = bytearray(args.sorted_aa.read_bytes())
        for at,tag in [(0x3f5c,nominal),(0x6f5c,mapped)]:
            assert struct.unpack_from("<II",raw,at)==(29,21)
            struct.pack_into("<I",raw,at,tag)
        source.write_bytes(raw)
        source.chmod(0o755)
        item = dict(source=observe(source), edits=[])
        for index,editor in enumerate(args.editors):
            for goal in (15,29):
                out = work / f"out-{nominal}-{mapped}-{index}-{goal}"
                sentinel = b"unused destination"
                out.write_bytes(sentinel)
                argv = [editor, *(["--force-rpath"] if goal==15 else []),
                        "--set-rpath", "$ORIGIN/a", "--output", out, source]
                proc = subprocess.run(argv, env=env, capture_output=True, timeout=45)
                record = dict(tool=index, goal=goal, status=proc.returncode,
                              error=proc.stderr.decode().strip())
                if proc.returncode == 0:
                    out.chmod(0o755)
                    record["published"] = observe(out)
                else:
                    record["sentinel_intact"] = out.read_bytes() == sentinel
                item["edits"].append(record)
        records[source.name]=item
print(json.dumps(dict(input=sha(args.sorted_aa), editors=[sha(p) for p in args.editors],
                      providers=providers, cases=records),indent=2))
