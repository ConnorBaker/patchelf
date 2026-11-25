"""Test an ordinary patchelf on the installed zlib package before and after moving it."""
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[4]
FIXTURE = ROOT / "research/compact-editor/active-table-source/lld-first/package"
sys.path.insert(0, str(FIXTURE))
import moved
import installed_zlib
sys.path.insert(0, str(ROOT / "research/denotation/package-binding"))
import compare


def bindings(exe, provider_dir, env):
    traced = moved.run(exe, env=env | {"LD_DEBUG": "bindings"})
    lines = traced.stderr.decode().splitlines()
    for symbol in ("uncompress2", "zlibVersion"):
        hits = [line for line in lines if f"binding file {exe} [" in line
                and re.search(r"symbol ."+symbol+r"'(?: |$)", line)]
        assert len(hits) == 1, hits
        provider = re.search(r" to (.+?) \[", hits[0])[1]
        assert Path(provider).samefile(provider_dir / installed_zlib.SONAME)
        if symbol == "uncompress2":
            assert "[ZLIB_1.2.9]" in hits[0]
    return {"provider_dir": provider_dir.name, "stdout": traced.stdout.decode(),
            "symbols": ["uncompress2@ZLIB_1.2.9", "zlibVersion"]}


def source_edit(tool, src, dst, request, orig):
    old = src.parents[1] / "old"
    env = moved.FIXED if orig else moved.FIXED | {"LD_LIBRARY_PATH": str(old)}
    before = bindings(src, old, env)
    assert before["stdout"] == "42 1.3 relocated package\n"
    return moved.write(tool, src, dst, request, orig) | {"source_bindings": before}


def moved_observed(exe, work, source):
    return moved.live(exe, work, source) | {
        "bindings": bindings(exe, exe.parents[1] / "lib", moved.FIXED)}


def check(work, candidate=None):
    script = moved.build(work)
    selected = ROOT / "editor/.lake/build/bin/patchelf"
    assert moved.sha(selected) == "d160ac2ff808dd47273e18d65409895503c7b448de7ddc5756aa704ff937f3ff"
    editors = {"lean": moved.LEAN, "upstream": work / "upstream", "selected": selected}
    if candidate:
        editors["candidate"] = candidate.resolve(strict=True)
    checks = installed_zlib.installed(work, editors, moved.OLD, moved.REQUESTED, moved_observed, source_edit)
    assert [checks["subjects"]["selected"][case]["edit"]["status"] for case in ("first", "existing")] == [1, 0]
    env, closure = compare.compile_reader(work)
    reader = Path(__file__).with_name("Read.lean")
    shutil.copyfile(reader, work / reader.name)
    for role, cases in checks["subjects"].items():
        for case, row in cases.items():
            if row["edit"]["status"]:
                continue
            files = work / ("z-" + case + "-" + role + "-relocated") / "bin"
            table = moved.run("readelf", "-rW", files / "original").stdout.decode()
            addr, = re.findall(r"^(\w+)\s+\w+ R_AARCH64_JUMP_SLOT\s+\w+ uncompress2@ZLIB_1.2.9\s", table, re.M)
            slot = int(addr, 16)
            subprocess.run(["lean", "-DwarningAsError=true", "--run", reader.name, files / "original", files / "edited",
                            str(slot), moved.OLD if case == "existing" else "", moved.REQUESTED],
                           check=True, cwd=work, env=env)
            row["source_slot_for_setRunpath_equation"] = slot
    return {"upstream_source": moved.SHA, "upstream_test_sha256": script,
            "semantic_reader_source": closure, "application_reader_sha256": moved.sha(reader),
            "executables": {role: moved.sha(tool) for role, tool in editors.items()},
            "harness_sha256": {p.name: moved.sha(p) for p in (
                Path(__file__), FIXTURE / "moved.py", FIXTURE / "installed_zlib.py",
                FIXTURE.parents[1] / "lld-startup/live.c")},
            "set_runpath": moved.REQUESTED, "existing_runpath": moved.OLD, **checks}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-zlib-first-runpath-") as directory:
        print(json.dumps(check(Path(directory), *(Path(arg) for arg in sys.argv[1:])),
                         sort_keys=True, indent=2))
