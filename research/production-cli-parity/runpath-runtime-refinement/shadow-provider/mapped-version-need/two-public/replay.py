"""Replay using a built eed16cfa production tree, its Lean 4.29.1 SDK, and a Git repository with the four cited sources."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
RESEARCH = "research/production-cli-parity/"
PREFIX = RESEARCH + "runtime-relocation-origin/implicit/"
ARCHIVE = {
    "Patchelf/Elf/ClassViewFrame": ("0ac8d765", PREFIX + "mapped-provider-frame/Patchelf/Elf/ClassViewFrame.lean"),
    "NoteMemoryView": ("bfa306be", PREFIX + "provider-string-roles/selector/NoteMemoryView.lean"),
    "MappedElection": ("bfa306be", PREFIX + "provider-string-roles/selector/MappedElection.lean"),
    "RoleLaw": ("1435a5a0", RESEARCH + "foreign-stored-needed/program-tables/loader-roles/RoleLaw.lean"),
}
def sha(data):
    return hashlib.sha256(data).hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("git", type=Path)
    p.add_argument("production", type=Path, help="directory containing lean/lakefile or its parent")
    p.add_argument("lean", type=Path, help="path to Lean executable")
    p.add_argument("writer", type=Path, help="rebuilt or recorded eed16cfa executable")
    p.add_argument("--gnu-note", type=Path, help="recorded AArch64 GNU true")
    args = p.parse_args()
    production = args.production.resolve()
    if (production / "lean/.lake").is_dir():
        production = production / "lean"
    lean, writer = args.lean.resolve(), args.writer.resolve()
    assert subprocess.check_output(["git", "-C", production, "rev-parse", "HEAD"]).decode().strip() == "eed16cfa19699af010f55ccafcdfa1b830ea576c"
    lake = production / ".lake"
    parent = lake / "build/lib/lean"
    expected = json.loads((ROOT / "public-native.json").read_text())
    with tempfile.TemporaryDirectory() as td:
        work = Path(td)
        # Lean looks for all modules with the same package prefix under the first matching directory.
        subprocess.run(["cp", "-as", str(parent / "Patchelf"), str(work / "Patchelf")], check=True)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (work, parent, lake / "packages/Cli/.lake/build/lib/lean"))))
        for name, (ref, path) in ARCHIVE.items():
            f = work / (name + ".lean")
            f.write_bytes(subprocess.check_output(["git", "-C", args.git, "show", ref + ":" + path]))
        for f in (ROOT / "sources").glob("*.lean"):
            shutil.copyfile(f, work / f.name)
        def run(*argv, ok=True):
            r = subprocess.run(argv, cwd=work, env=env, capture_output=True, text=True)
            if (r.returncode == 0) != ok:
                raise RuntimeError((argv, r.returncode, r.stdout, r.stderr))
            return r.stdout + r.stderr
        for n in [*ARCHIVE, "NoteSelectors", "NoteFrameCapture", "NoteByUse", "ForeignOutput", "ForeignArgs",
                  "NeededDash", "ForeignCache", "ForeignFile", "ForeignIngress", "ForeignMain", "Swap",
                  "LiteralWitness", "PublicControl", "NoteControl", "ActualNote"]:
            log = run(lean, "-j1", "-DwarningAsError=true", "-o", n + ".olean", n + ".lean")
            assert "sorryAx" not in log
            if n == "LiteralWitness":
                assert "acquired literal argument witness" in log
        for name, case in expected["cases"].items():
            src = gzip.decompress((ROOT / "fixtures" / (name + ".gz")).read_bytes())
            assert sha(src) == case["source"]
            (work / "input.elf").write_bytes(src)
            os.chmod(work / "input.elf", 0o755)
            print(name, run(lean, "--run", "PublicControl.lean", "input.elf").strip())
            out = work / "published.elf"
            out.unlink(missing_ok=True)
            run(writer, *case["args"])
            assert sha(out.read_bytes()) == case["witness_and_output"] and os.access(out, os.X_OK)
            assert (work / "input.elf").read_bytes() == src
        if args.gnu_note:
            sample = args.gnu_note.resolve()
            assert sha(sample.read_bytes()) == "a82c1b5fd392d72148d53992a860224ff3753cb2dc8909e9bdd1620e54ee1b88"
            print(run(lean, "--run", "NoteControl.lean", sample, "700:31").strip())
            print(run(lean, "--run", "NoteControl.lean", sample, "612:31", ok=False).strip())
            print(run(lean, "--run", "ActualNote.lean", sample).strip())
    print("PASS; replayed writer SHA256", sha(writer.read_bytes()))

if __name__ == "__main__":
    main()
