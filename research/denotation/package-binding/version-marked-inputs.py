"""Rebuild the two original cache-marked files using the pinned GNU C fixtures and official scripts.

Run with Lean 4.36.0-rc2 on PATH and the broader Lean library built. --prepare DIR supplies
the eight inputs used by the version-pivot-source replay. Equal-length temporary paths let
the real cache builder query private libraries. Replacing their prefix restores the historical
RUNPATH and cache descriptors; each complete ELF is checked against the official receipt.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PIN = "2b4b49d36b62690860414dd127f567be4f1f3208"
RECORDED = Path("/tmp/elf-format-suite.CSK8BBKA")
CASES = [
    ("edits", 52, "main-addr", "cached-before-add", "dropped-add", "cached-after-add", "cache-request", "ADD"),
    ("symtab", 37, "main", "sym-before", "dropped-sym", "sym-after", "sym-request", "SET"),
]


def prepare(work, baseline, candidate):
    receipt = json.loads((HERE / "version-retag-frame-suite.json").read_bytes())
    digest = lambda b: hashlib.sha256(b).hexdigest()
    assert digest(baseline.read_bytes()) == receipt["comparators"]["broader"]
    assert len(bytes(work)) == len(bytes(RECORDED)) and work != RECORDED
    suite = work / "up/tests"
    suite.parent.mkdir()
    sp.run(["bash", HERE / "stable-version-inputs.sh", "--marked-fixtures", suite], cwd=ROOT, check=True)
    (suite.parent / "src").mkdir()
    (suite.parent / "src/patchelf").symlink_to(baseline)
    env = dict(os.environ, LC_ALL="C", PATH="/usr/bin:/bin")
    for k in list(env):
        if k.startswith("LD_"):
            del env[k]
    kit = work / "prepared"
    kit.mkdir()
    erase = work / "Erase.lean"
    erase.write_text("""import Editor.ResolutionCache
def main (args : List String) : IO Unit := do
  let [input, output] := args | throw (IO.userError "expected input and output")
  let src ← IO.FS.readBinFile input
  unless Editor.Dynamic.cacheMarker src do throw (IO.userError "missing cache marker")
  IO.FS.writeBinFile output (← IO.ofExcept (Editor.ResolutionCache.edit src (fun _ => pure true) pure))
""")
    for kind, cut, app, orig, mid, out, request, role in CASES:
        name = f"build-resolution-cache-{kind}"
        script = sp.check_output(["git", "show", f"{PIN}:tests/{name}.sh"], cwd=ROOT).splitlines(keepends=True)
        # Keep the real $0; the upstream program uses it to choose its scratch directory.
        sp.run(["sh", "-ec", b"".join(script[:cut]), name+".sh"], cwd=suite, env=env, check=True)
        expected = receipt["cache_intermediates"][role]
        op, spelling, file = expected["argv"]
        assert Path(file).name == app and op.encode() in script[cut]
        src = suite / file
        original = src.read_bytes()
        # BUILD has recorded the physical directory in its NOTE as well as the path operand.
        assert original.count(bytes(work)) == 2
        (kit/orig).write_bytes(original.replace(bytes(work), bytes(RECORDED)))
        (kit/request).write_text(spelling+"\n")
        assert digest((kit/orig).read_bytes()) == expected["before"]
        libs = suite / "scratch" / name / ("libsC" if kind == "edits" else "libs")
        sp.run(["sh", "-ec", b"".join(script[:cut+1]), name+".sh"], cwd=suite, env=env, check=True)
        sp.run([baseline, op, spelling, "--output", kit/out, kit/orig], env=env, check=True)
        assert src.read_bytes().replace(bytes(work), bytes(RECORDED)) == (kit/out).read_bytes()
        assert digest((kit/out).read_bytes()) == expected["f484_published"]
        proofenv = dict(os.environ, LEAN_PATH=str(ROOT/"editor/.lake/build/lib/lean"))
        sp.run(["lean", "--run", erase, kit/orig, kit/mid], env=proofenv, check=True)
        assert digest((kit/mid).read_bytes()) == expected["actual_ResolutionNote_drop"]
        for before in (kit/orig, kit/mid):
            sp.run([candidate or baseline, op, spelling, "--output", work/"answer", before], env=env, check=True)
            assert (work/"answer").read_bytes() == (kit/out).read_bytes()
        for item in (orig, mid, out):
            (kit/item).chmod(0o755)
            for mode in ({}, {"LD_BIND_NOW":"1"}):
                run = sp.run([kit/item], env={**env, **mode, "LD_LIBRARY_PATH":str(libs)}, capture_output=True)
                assert (run.returncode, run.stdout) == (46, b"Hello World\nThis is foo()!\nThis is bar()!\nResult is 46\n")
        for option in ("--dyn-syms", "--version-info"):
            assert sp.check_output(["readelf", "-W", option, kit/mid], env=env) == sp.check_output(
                ["readelf", "-W", option, kit/out], env=env)
        syms = lambda file: sorted(line.split()[-1] for line in sp.check_output(
            ["readelf", "-sW", file], env=env).splitlines() if len(line.split()) > 6 and line.split()[3] == b"SECTION")
        if kind == "symtab":
            assert len(syms(suite/"main-emit-relocs")) >= 5 and syms(suite/"main-emit-relocs") == syms(kit/out)
        print(f"{role} {expected['before']} -> {expected['actual_ResolutionNote_drop']} -> {expected['f484_published']}")
    return kit


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepare", type=Path, help="copy eight verified proof inputs into a new directory")
    parser.add_argument("--baseline", type=Path, default=ROOT/"editor/.lake/build/bin/patchelf",
                        help="f484a71c ordinary broader editor")
    parser.add_argument("--native", type=Path, help="also require this ordinary candidate to publish the exact files")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="elf-marked-input.", dir="/tmp") as temp:
        result = prepare(Path(temp), args.baseline.resolve(), args.native.resolve() if args.native else None)
        if args.prepare:
            shutil.copytree(result, args.prepare)
