"""Cold-build the comparison and cross-check its answers with fresh native processes."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

def native(path, names):
    class Info(ctypes.Structure):
        _fields_ = [(key, ctypes.c_void_p) for key in ("fname", "base", "sname", "saddr")]
    obj = ctypes.CDLL(str(path))
    dladdr = ctypes.CDLL(None).dladdr
    dladdr.argtypes = [ctypes.c_void_p, ctypes.POINTER(Info)]
    values = {}
    for name in names:
        try:
            fn = getattr(obj, name)
        except AttributeError:
            values[name] = None
            continue
        addr = ctypes.cast(fn, ctypes.c_void_p).value
        info = Info()
        assert dladdr(addr, ctypes.byref(info)) and info.base
        fn.argtypes = []
        fn.restype = ctypes.c_int
        assert fn() == 42, (path, name)
        values[name] = addr - info.base
    return values

if sys.argv[1] == "native":
    print(json.dumps(native(Path(sys.argv[2]), sys.argv[3:])))
    sys.exit(0)

parser = argparse.ArgumentParser(description=__doc__)
for key in ["sdk", "lib", "editor", "originals", "separated", "collisions", "work"]:
    parser.add_argument("--" + key, type=Path, required=True)
a = parser.parse_args()
a.work.mkdir()
here = Path(__file__).resolve().parent
env = dict(os.environ, PATH=str(a.sdk / "bin") + ":" + os.environ["PATH"],
           LEAN_PATH=str(a.work.resolve()) + ":" + str(a.lib.resolve()))

def run(*args):
    return subprocess.check_output(args, env=env, cwd=a.work, text=True)

for name in ["CallableLookup", "Main"]:
    (a.work / (name + ".lean")).write_bytes((here / (name + ".lean")).read_bytes())
    run("lean", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean")
run("leanchecker", "CallableLookup", "Main")
mapping = a.work.resolve() / "names"
mapping.write_text("stub changed\n")
report = {}
for style in ["gnu", "both"]:
    src = a.originals / f"suffix-{style}-split.so"
    edited = a.work.resolve() / (style + "-edited.so")
    run(a.editor, "--remove-rpath", "--rename-dynamic-symbols", mapping, "--output", edited, src)
    collision = lambda suffix: a.collisions / (style + suffix + ".so")
    pairs = [
        ("ordinary", src, edited, False),
        ("separated", src, a.separated / f"suffix-{style}-separated.so", True),
        ("full_collision", collision(""), collision("-pauG"), True),
        ("other_hash", collision(""), collision("-changed"), False),
        ("last_bit", collision(""), collision("-pati"), False),
        ("common", collision(""), collision("-common"), True),
        ("common_section_renamed", collision("-section"), collision("-common-section"), False),
    ]
    for case, left, right, expected in pairs:
        result = json.loads(run("lean", "--run", "Main.lean", left, right))
        assert result["all_queries"] == expected, (case, result)
        for key, file in [("before", left), ("after", right)]:
            hits = result[key]["hits"]
            assert json.loads(run(sys.executable, here / "replay.py", "native", file, *hits)) == hits
            result[key]["file_sha256"] = hashlib.sha256(file.read_bytes()).hexdigest()
        report[style + "/" + case] = result
print(json.dumps(report, indent=2, sort_keys=True))
