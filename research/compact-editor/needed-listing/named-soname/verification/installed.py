"""Run installed ELF packages across resolution-note construction, erasure, and reconstruction."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

research = Path(__file__).resolve().parents[4]
notes = runpy.run_path(str(research / "denotation/cache/proposed-native-loader/replay.py"))["note_from_file"]
cases = json.loads((research.parent / "editor/tests/upstream-suite.json").read_text())["installed_interpreter"]["cases"]
env = {k: v for k, v in os.environ.items() if k not in ("LD_PRELOAD", "LD_LIBRARY_PATH", "PATCHELF_DEBUG")}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(*args):
    return subprocess.run(args, capture_output=True, env=env, check=True).stdout


def observe(tool, package, root):
    src = Path(package["original"])
    assert digest(src) == package["original_sha256"]
    file = root / "bin" / src.name
    file.parent.mkdir()
    (root / "lib").symlink_to(src.parent.parent / "lib")
    shutil.copy2(src, file)
    file.chmod(0o755)
    path = run(tool, "--print-rpath", file).removesuffix(b"\n")
    path = path + (b":" if path else b"") + os.fsencode(root / "missing")
    actions = [("original", [], False), ("build", ["--build-resolution-cache"], True),
               ("repeat", ["--build-resolution-cache"], True), ("edit", ["--set-rpath", path], False),
               ("rebuild", ["--build-resolution-cache"], True)]
    rows = []
    for phase, request, cached in actions:
        if request:
            assert run(tool, *request, file) == b""
        descriptor = notes(file)
        assert len(descriptor) == int(cached)
        output = run(file, *package["argv"]).decode()
        assert output == package["expected_stdout"]
        rows.append(dict(phase=phase, file_sha256=digest(file), descriptor=[b.hex() for b in descriptor],
                         stdout=output, mtime_ns=file.stat().st_mtime_ns))
    assert rows[1]["file_sha256"] == rows[2]["file_sha256"]
    assert rows[1]["mtime_ns"] == rows[2]["mtime_ns"]
    shutil.rmtree(file.parent)
    (root / "lib").unlink()
    return rows


with TemporaryDirectory(prefix="elf-installed-cache-") as temp:
    result = {label: {p["package"]: observe(Path(tool).resolve(), p, Path(temp)) for p in cases}
              for label, tool in (arg.split("=", 1) for arg in sys.argv[1:])}
print(json.dumps(result, indent=2))
