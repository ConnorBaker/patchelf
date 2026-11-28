"""Replay the common first-BUILD candidate against the selected command and pinned upstream.

Usage: python3 -B common-note.py PINNED_CPP SELECTED COMMON_THEORY [BROADER]
The two commands and the candidate's theory directory must already be built.
"""
from pathlib import Path
import hashlib
import json
import runpy
import shutil
import struct
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SAVED = json.loads((HERE / "common-note-comparison.json").read_text())
PACKAGE = runpy.run_path(str(HERE / "detached-first.py"))
ENV = PACKAGE["P"]["ENV"]
build = PACKAGE["build"]


def run(*args, cwd=None, env=ENV):
    return subprocess.run(args, cwd=cwd, env=env, check=True, text=True, errors="surrogateescape", capture_output=True).stdout


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def nominal(path):
    data = path.read_bytes()
    ph = struct.unpack_from("<Q", data, 32)[0]
    step, count = struct.unpack_from("<HH", data, 54)
    rows = [struct.unpack_from("<IIQQQQQQ", data, ph + i * step) for i in range(count)]
    return [data[row[2]:row[2] + row[5]] for row in rows if row[0] == 4]


def named(path):
    data = path.read_bytes()
    return [data[row[4]:row[4] + row[5]] for _, _, row, _ in PACKAGE["sections"](data) if row[1] == 7]


def repeat(source, output, tools):
    for tool in tools:
        assert build(tool, source, output)
        assert output.read_bytes() == source.read_bytes()


def remove(source, output, tools, guest=None):
    for tool in tools:
        run(tool, "--remove-rpath", "--output", output, source)
        assert run(tool, "--print-rpath", output) == "\n"
        assert ".note.nixos.ldcache" not in run("readelf", "-SW", output)
        if guest:
            assert not guest(output, source.parent / "lib")


def lean(theory, file, *args):
    command = ["lake", "env", "lean"]
    if args:
        command.append("--run")
    subprocess.run(command + [HERE / file, *args], cwd=theory, check=True)


def stock(work, cpp, selected, common, theory):
    suite = work / "up"
    suite.mkdir()
    archive = work / "suite.tar"
    run("git", "archive", "--output", archive, SAVED["upstream"], cwd=ROOT)
    with tarfile.open(archive) as tar:
        tar.extractall(suite, filter="data")
    run("sh", "bootstrap.sh", cwd=suite)
    run("./configure", f"CXXFLAGS=-g -O2 -ffile-prefix-map={suite}=.", cwd=suite)
    tests = suite / "tests"
    run("make", "-j4", "main", "main-no-pie", "main-no-pie-rpath", "main-emit-relocs",
        "pad-to-page", "libbar.so", "libfoo.so", cwd=tests)
    checks = SAVED["releases"]["six_official_cache_scripts"]
    for script, count in checks.items():
        answers = []
        for tool in (selected, common):
            shutil.copy2(tool, suite / "src/patchelf")
            run("sh", "-e", script, cwd=tests)
            directory = tests / "scratch" / script.removesuffix(".sh")
            answers.append({f.relative_to(directory): sha(f) for f in directory.rglob("*") if f.is_file()})
        assert answers[0] == answers[1] and len(answers[0]) == count, script
        print(f"{script}: all {len(answers[0])} file contents agree", flush=True)

    src, old, out, cpp_out = [tests / (n + ".so") for n in ("libbar", "old", "common", "cpp")]
    path = run(common, "--print-rpath", src).strip()
    assert path.startswith("/") and not Path(path).exists()
    assert all(build(tool, src, dest) for tool, dest in [(selected, old), (cpp, cpp_out), (common, out)])
    assert old.read_bytes() == out.read_bytes()
    original, = nominal(src)
    first, retained = nominal(cpp_out)
    assert retained == original and nominal(out) == [original + first]
    assert named(src) == [original] and named(out) == [original, first] and named(cpp_out) == [first, original]
    for edited in (out, cpp_out):
        repeat(edited, tests / "repeated.so", (selected, cpp, common))
    remove(out, tests / "removed.so", (selected, cpp, common))
    lean(theory, "CommonBuildSource.lean", src, out)
    lean(theory, "AttachedBuildSource.lean", src, out)
    variant, predicted = tests / "flags.so", tests / "flags-built.so"
    lean(theory, "DirectoryValues.lean", src, out, variant, predicted)
    actual = tests / "flags-selected.so"
    assert build(selected, variant, actual) and actual.read_bytes() == predicted.read_bytes()
    for image, flags in ((src, "MS"), (out, "MS"), (variant, "M"), (actual, "M")):
        row, = [line for line in run("readelf", "-SW", image).splitlines() if " .comment " in line]
        assert row.split()[-4] == flags


def relocated(work, cpp, selected, common, theory, broader=None):
    moved, guest, span, label, slot = PACKAGE["prepare"](work, cpp, selected)
    cases = [("plain", "plain", None), ("erased", "erased", label[3]),
             ("labels", "label-high", 4096), ("header", "label-header", 32),
             ("slot", "label-slot", slot), ("symbol", "reserved-section", None)]
    for case, key, va in cases:
        src, dest = moved / (case + ".so"), moved / (case + "-common.so")
        receipt = SAVED["releases"]["seven_public_BUILD"][key]
        assert sha(src) == receipt["original"]["sha256"] and not guest(src)
        assert not build(selected, src, moved / "selected-output.so")
        ok = build(common, src, dest)
        assert ok == (receipt["status"] == 0)
        if ok:
            assert sha(dest) == receipt["output"]["sha256"]
            assert len(guest(dest)) == 1 and nominal(dest) == named(dest)
            assert span(src, va, label[5]) == span(dest, va, label[5])
            repeat(dest, moved / "repeat.so", (selected, cpp, common))

    src, cached = moved / "erased.so", moved / "erased-common.so"
    assert run(common, "--print-rpath", src).strip() == "$ORIGIN/lib"
    lean(theory, "CommonBuildSource.lean", src, cached)
    remove(cached, moved / "remove.so", (selected, cpp, common), guest)
    (moved / "lib/pkgz.so.1").symlink_to("libz.so.1")
    for origin in (src, cached):
        for tool in (cpp, selected, common):
            edited, rebuilt = moved / "renamed.so", moved / "rebuilt.so"
            run(tool, "--print-needed", "--replace-needed", "libz.so.1", "pkgz.so.1", "--output", edited, origin)
            fields = PACKAGE["P"]["fields"](edited)
            assert "pkgz.so.1" in fields["needed"] and "libz.so.1" not in fields["needed"]
            assert fields["runpath"] == ["$ORIGIN/lib"] and not fields["cache_section"] and not guest(edited)
            if tool == cpp:
                data = edited.read_bytes()
                ph = struct.unpack_from("<Q", data, 32)[0]
                stride, count = struct.unpack_from("<HH", data, 54)
                vacancy = [i for i in range(count) if struct.unpack_from("<I", data, ph + i * stride)[0] == 0]
                sections = PACKAGE["sections"](data)
                vacant_sections = [i for i, _, row, _ in sections if i and row[1] == 0]
                label_row = next(row for _, _, row, name in sections if name == b".shstrtab")
                pool = data[label_row[4]:label_row[4] + label_row[5]]
                assert pool.index(b".note.nixos.ldcache\0") == 253 and not nominal(edited) and not named(edited)
                resource = count, len(sections), vacancy, vacant_sections
                assert resource == ((9, 30, [2], [1]) if origin == src else (8, 29, [], []))
                if origin == cached and broader is not None:
                    out = moved / "broad-after-rename.so"
                    assert build(broader, edited, out)
                    assert len(guest(out)) == 1 and len(nominal(out)) == 1 and nominal(out) == named(out)
                    _, _, packet, _ = next(h for h in PACKAGE["sections"](out.read_bytes())
                                           if h[3] == b".note.nixos.ldcache")
                    va, offset = packet[3], packet[4]
                    assert span(edited, va, "backing").strip() in (b"other mapping", b"unmapped")
                    assert span(out, va, "backing").split() == [b"package", b"r--p", str(offset).encode()]
                    assert span(out, va, 1) == named(out)[0][:1]
                    repeat(out, rebuilt, (broader,))
            assert build(cpp, edited, rebuilt)
            expected = origin != cached or tool != cpp
            assert build(common, edited, rebuilt) == expected


if __name__ == "__main__":
    if len(sys.argv) not in (4, 5):
        raise SystemExit("common-note.py PINNED_CPP SELECTED COMMON_THEORY [BROADER]")
    cpp, selected, theory = (Path(arg).resolve() for arg in sys.argv[1:4])
    broader = Path(sys.argv[4]).resolve() if len(sys.argv) == 5 else None
    common = theory / ".lake/build/bin/patchelf-theory"
    lean(theory, "AttachedBuildOffer.lean")
    with tempfile.TemporaryDirectory(prefix="elf-note-") as directory:
        work = Path(directory)
        stock(work, cpp, selected, common, theory)
        relocated(work, cpp, selected, common, theory, broader)
