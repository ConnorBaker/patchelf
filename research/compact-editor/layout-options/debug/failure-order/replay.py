"""Check stderr, publication and a glibc call across two inputs on Linux."""
import os
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[5] / "editor/tests"))
from comparison import ENV, library, run


def check(work, commands):
    empty, live, blocker = (work / p for p in ("empty", "live", "regular"))
    empty.mkdir()
    live.mkdir()
    blocker.touch()
    soname = "libphase37.so"
    library(live / soname, "int answer(void) { return 37; }", "-Wl,-soname," + soname)
    inputs = [work / "one", work / "two"]
    paths = [f"{empty}:{live}", f"{empty}:{blocker}:{live}"]
    for path, file in zip(paths, inputs):
        library(file, "extern int answer(void); int observe(void) { return answer(); }",
                "-Wl,--build-id=sha1", "-Wl,-rpath," + path, "-L" + str(live), "-lphase37")
    no_note = work / "without-build-id"
    library(no_note, "extern int answer(void); int observe(void) { return answer(); }",
            "-Wl,-rpath," + paths[1], "-L" + str(live), "-lphase37")
    no_note_bytes = no_note.read_bytes()
    originals = [f.read_bytes() for f in inputs]
    split = work / "split.debug"
    run(["objcopy", "--only-keep-debug", inputs[0], split])
    split_bytes = split.read_bytes()
    stamp = 1111111111000000000
    for role, cmd in zip(("upstream", "candidate"), commands):
        def invoke(*args, env=ENV):
            return run([cmd, *args], cwd=work, env=env, ok=False)

        def consumer(file):
            assert run([sys.executable, "-c",
                        "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).observe())", file]).stdout == "37\n"

        for file, data in zip(inputs, originals):
            file.write_bytes(data)
            os.utime(file, ns=(stamp, stamp))
            consumer(file)
        r = invoke("--debug", "--print-rpath", "--shrink-rpath", "one", "two")
        assert r.returncode == 1 and r.stdout.splitlines() == paths
        lines = r.stderr.splitlines()
        removed = f"removing directory '{empty}' from RPATH"
        assert lines.count(removed) == 2 and lines[0] == removed
        assert lines[lines.index("writing one") + 1] == removed and "writing two" not in lines
        assert str(blocker / soname) in r.stderr and "not a directory" in r.stderr.lower()
        for index, (file, data) in enumerate(zip(inputs, originals)):
            assert (file.read_bytes() != data) == (index == 0)
            assert (file.stat().st_mtime_ns != stamp) == (index == 0)
            consumer(file)
        assert invoke("--print-rpath", "one").stdout == f"{live}\n"
        r = invoke("--debug", "--build-resolution-cache", "two")
        assert r.returncode == 0, r.stderr
        assert f"resolved {soname} to ?{blocker}:={live / soname}" in r.stderr.splitlines()
        consumer(inputs[1])

        no_note.write_bytes(no_note_bytes)
        os.utime(no_note, ns=(stamp, stamp))
        r = invoke("--debug", "--build-resolution-cache", no_note)
        assert f"resolved {soname} to ?{blocker}:={live / soname}" in r.stderr.splitlines()
        if r.returncode:
            assert no_note.read_bytes() == no_note_bytes and no_note.stat().st_mtime_ns == stamp
        consumer(no_note)
        print(role, "without PT_NOTE", r.returncode)

        os.utime(split, ns=(stamp, stamp))
        for mode, flags, env in (("quiet", [], ENV), ("flag", ["--debug"], ENV),
                                 ("empty", [], ENV | {"PATCHELF_DEBUG": ""}),
                                 ("zero", [], ENV | {"PATCHELF_DEBUG": "0"})):
            r = invoke(*flags, "--print-rpath", "--shrink-rpath", split, env=env)
            assert (r.returncode, r.stdout) == (0, "")
            if role == "upstream" or mode == "quiet":
                assert r.stderr == ("no dynamic section\n" * (0 if mode == "quiet" else 2))
            print(role, mode, repr(r.stderr))
        r = invoke("--debug", "--print-rpath", "--print-needed", split)
        assert r.returncode == 1 and r.stdout == ""
        if role == "upstream":
            assert r.stderr.startswith("no dynamic section\npatchelf: ")
        r = invoke("--debug", "--print-rpath", split, "--set-rpath")
        assert r.returncode == 1 and r.stdout == "" and r.stderr.startswith("patchelf: ")
        print(role, "missing argument", r.stderr.strip())
        assert split.read_bytes() == split_bytes and split.stat().st_mtime_ns == stamp


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: replay.py UPSTREAM CANDIDATE")
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), [Path(p).resolve() for p in sys.argv[1:]])
