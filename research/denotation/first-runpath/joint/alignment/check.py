"""Compile three source alignments and read the actual edited array headers and members."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
h = runpy.run_path(str(HERE.parents[1] / "construction/replay.py"))["h"]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read_array(data):
    _, _, _, sections = h["directory"](data)
    arrays = [s for _, s in sections if s[1] == 15]
    (array,) = arrays
    invalid = [i for i, s in sections if s[2] & 2 and s[8] > 1 and s[3] % s[8]]
    return array, data[array[4]:array[4] + array[5]], invalid


def check(native, expect_invalid):
    run = h["run"]
    cases = []
    with tempfile.TemporaryDirectory(prefix="patchelf-finalizer-align-") as tmp:
        work = Path(tmp)
        h["sources"](work)
        sub = Path("scratch/verdef-relocate")
        src = sub / "vexe-lld"
        out = work / "edited"
        for align in (8, 16, 32):
            (work / "extra.c").write_text(
                "static void done(void) {}\n"
                "static void (*const item)(void) __attribute__((section(\".fini_array.00101\"),"
                f"aligned({align}),used)) = done;\n")
            run("cc", "-O0", "-no-pie", "-fno-pie", "-fuse-ld=lld", "-rdynamic",
                "-Wl,--version-script=" + str(sub / "vexe.map"), "-o", src, sub / "vexe.c",
                "extra.c", cwd=work)
            original = (work / src).read_bytes()
            run(native, "--set-rpath", h["REQUEST"], "--output", out, work / src)
            assert run(native, "--print-rpath", out).stdout == h["REQUEST"].encode() + b"\n"
            out.chmod(0o755)
            assert run(work / src).stdout == run(out).stdout == b"42"
            edited = out.read_bytes()
            before, words, bad_before = read_array(original)
            after, new_words, bad_after = read_array(edited)
            assert not bad_before and before[8] == align
            assert after[3] + 8 == before[3] and new_words[8:] == words
            assert int.from_bytes(new_words[:8], "little") == h["image"](original)[0][13]
            assert after[8] == (align if expect_invalid else 8)
            assert len(bad_after) == int(expect_invalid and align > 8)
            cases.append(dict(requested_alignment=align, source=digest(original), output=digest(edited),
                              before=[before[3], before[8]], after=[after[3], after[8]],
                              misaligned_allocated_sections=bad_after, process_stdout="42"))
    return dict(native=digest(native.read_bytes()), cases=cases)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("native", type=Path, nargs="?")
    parser.add_argument("--expect-invalid", action="store_true")
    args = parser.parse_args()
    expected = json.loads((HERE / ("original.json" if args.expect_invalid else "corrected.json")).read_text())
    with tempfile.TemporaryDirectory(prefix="patchelf-array-editor-") as tmp:
        if args.native:
            native = args.native.resolve(strict=True)
        else:
            package = runpy.run_path(str(HERE.parent / "package/check.py"))
            commit = "6c769c6aa" if args.expect_invalid else "095114b55"
            native = package["build_pinned"](Path(tmp), commit)
        result = check(native, args.expect_invalid)
    assert result["cases"] == expected["cases"]
    if not args.native:
        assert result["native"] == expected["native"]
    print(json.dumps(result, indent=2))
