"""Rebuild the two allocator sources, check their equation and run actual PHT, page and note consumers."""
from pathlib import Path
import hashlib
import io
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile

from comparison_source import ORIGINAL, SOURCE, previous_module, tail_module

here = Path(__file__).resolve().parent
repo = here.parents[3]
run = lambda *args, **kw: subprocess.run(args, check=True, **kw)
digest = lambda file: hashlib.sha256(file.read_bytes()).hexdigest()


def native_cases(stage, binary):
    sys.path.insert(0, str(stage / "editor/tests"))
    import comparison as tests
    work = stage / "fixtures"
    work.mkdir()
    cpp = work / "upstream"
    cpp.mkdir()
    for name in ("patchelf.cc", "patchelf.h", "elf.h"):
        (cpp / name).write_bytes(subprocess.check_output(["git", "-C", repo, "show", f"{tests.UPSTREAM}:src/{name}"]))
    upstream = cpp / "patchelf"
    run("c++", "-std=c++17", "-O0", "-D_FILE_OFFSET_BITS=64", cpp / "patchelf.cc", "-o", upstream)
    tests.libraries(work)
    tests.program_headers.check(binary, work, tests.run, tests.readelf, tests.dynamic, tests.OLD, tests.NEW)
    tests.page_size.check(upstream, binary, work, tests.run, tests.readelf, tests.dynamic, tests.OLD, tests.NEW)
    tests.resolution_note.check(upstream, binary, work, tests.run, tests.sections)
    print("program_headers, page_size and resolution_note passed")


def verify(stage):
    archive = subprocess.check_output(["git", "-C", repo, "archive", ORIGINAL, "editor"])
    with tarfile.open(fileobj=io.BytesIO(archive)) as files:
        files.extractall(stage, filter="data")
    proofs = stage / "editor/proofs"
    battery = proofs / ".lake/packages/batteries"
    battery.parent.mkdir(parents=True)
    revision = json.loads((proofs / "lake-manifest.json").read_text())["packages"][0]["rev"]
    run("git", "clone", "-q", "--shared", repo / "editor/proofs/.lake/packages/batteries", battery)
    run("git", "-C", battery, "checkout", "-q", "--detach", revision)
    run("lake", "build", "Batteries.Tactic.OpenPrivate", cwd=proofs)
    run("lake", "build", "Editor.Dynamic", cwd=stage / "editor")
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=proofs, text=True).strip()
    env = os.environ | {"LEAN_PATH": str(stage) + ":" + paths}

    def lean(*args):
        run("lean", "-DwarningAsError=true", *args, cwd=stage, env=env)

    source = stage / SOURCE
    old = source.read_text()
    (stage / "Previous.lean").write_text(previous_module(old))
    lean("-o", "Previous.olean", "Previous.lean")
    (stage / "Baseline.lean").write_text("""import Previous
open Editor Editor.Header Editor.Dynamic
theorem exactCopy : @Comparison.previous = @freshPlace := rfl
#print axioms exactCopy
""")
    lean("-o", "Baseline.olean", "Baseline.lean")
    run("leanchecker", "--fresh", "Baseline", cwd=stage, env=env)
    run("git", "apply", here / "layout.patch", cwd=stage)
    run("lake", "build", "patchelf", cwd=stage / "editor")
    binary = stage / "editor/.lake/build/bin/patchelf"
    assert digest(binary) == "4fdbf8dc8ae5dc95d4e4b03150023893b3e7e2d0551eed7e1c1ccad0036d6258"
    (stage / "Tail.lean").write_text(tail_module(old, source.read_text()))
    shutil.copyfile(here / "Agree.lean", stage / "Agree.lean")
    for module in ("Previous", "Tail", "Agree"):
        lean("-o", module + ".olean", module + ".lean")
    run("leanchecker", "--fresh", "Agree", cwd=stage, env=env)
    native_cases(stage, binary)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-fresh-layout-") as tmp:
        verify(Path(tmp))
