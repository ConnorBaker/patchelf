"""Exercise ordinary link/load and compare the selected actions on identical input bytes."""
import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("editor", type=Path, help="built predecessor editor and its maintained tests")
parser.add_argument("other", type=Path, help="second native (typed or unchanged)")
parser.add_argument("packages", type=Path, help="forced-stage/prepare.py capture")
parser.add_argument("fit", type=Path, help="nix-fixup/multiple/set_cases.py set-inputs")
args = parser.parse_args()
repo = Path(sp.check_output(["git", "-C", Path(__file__).parent, "rev-parse", "--show-toplevel"], text=True).strip())
editor = args.editor.resolve()
sys.dont_write_bytecode = True
sys.path.insert(0, str(editor/"tests"))
import comparison as tests
tools = [editor/".lake/build/bin/patchelf", args.other.resolve()]
digest = lambda b: hashlib.sha256(b).hexdigest()
with TemporaryDirectory(prefix="patchelf-name-callers-") as scratch:
    work = Path(scratch)
    cpp = work/"patchelf-cpp"
    for name in ("patchelf.cc", "patchelf.h", "elf.h"):
        (work/name).write_bytes(sp.check_output(["git", "-C", repo, "show", f"{tests.UPSTREAM}:src/{name}"]))
    sp.run(["c++", "-std=c++17", "-O0", "-D_FILE_OFFSET_BITS=64", work/"patchelf.cc", "-o", cpp], check=True)
    for ordinal, tool in enumerate(tools):
        case = work/str(ordinal)
        case.mkdir()
        tests.libraries(case)
        tests.versioned_replacement(cpp, tool, case)
        tests.store_hashes(cpp, tool, case, None)
        tests.runtime_symbols.pool_observers(tool, case, tests.library, tests.sections, tests.dynamic, tests.run)
        tests.prepend.check(cpp, tool, case, tests.library, tests.run, tests.readelf, tests.dynamic, tests.sections)
    counts = Counter()
    dst = work/"result"
    def compare(src, flags, kind, expected=None):
        original = src.read_bytes()
        results = []
        for binary in tools:
            dst.write_bytes(b"previous destination")
            p = sp.run([binary, *flags, "--output", dst, src], capture_output=True)
            out = dst.read_bytes()
            results.append((p.returncode, p.stdout, p.stderr, out))
            assert original == src.read_bytes()
            if expected is not None:
                assert p.returncode == 0 and out == expected
        assert results[0] == results[1], (src, flags)
        counts[kind+(":refusal" if results[0][0] else ":success")] += 1
    for case in sorted(args.packages.iterdir()):
        argv = (case/"args").read_text().splitlines()[:-1]
        source, mid = case/"original.so", case/"mid.so"
        final = (case/"seq.so").read_bytes()
        compare(source, argv, "wheel-combined", final)
        compare(source, argv[3:], "wheel-path", mid.read_bytes())
        compare(mid, argv[:3], "wheel-needed", final)
        for source, flags in [(source, argv), (mid, argv[:3])]:
            compare(source, ["--no-clobber-old-sections", *flags], "wheel-keep")
    for row in args.fit.read_text().splitlines():
        name, src, path, out = row.split("\t")
        compare(Path(src), ["--set-rpath", path], "fitting")
        compare(Path(src), ["--no-clobber-old-sections", "--set-rpath", path], "fitting-keep")
    print(json.dumps({"natives": [digest(t.read_bytes()) for t in tools], "upstream": tests.UPSTREAM,
                      "cpp": digest(cpp.read_bytes()), "matched": counts}, sort_keys=True))
