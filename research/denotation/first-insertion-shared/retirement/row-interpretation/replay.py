"""Rebuild the candidate and compare the previous source-level file operations on all inputs."""
import argparse
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASE = "10bfd8e4e809cff2f68263ddd231ad6f2e920dca"


def snapshot(src, common):
    def take(first, next_):
        start = src.index(first)
        return src[start:src.index(next_, start + len(first))]

    before = common["snapshot"](src)
    before = before.replace("readings observedAt keepDynamicObjects from",
                            "readings observedAt keepDynamicObjects rowPermission from")
    rows = (take("def prefixPermission (", "/-- Deletion retains") +
            take("def prefixWords (", "def prefixPayload") +
            take("def insertPrefix (", "abbrev NumericWriter") +
            take("def checkedWords (", "/-- Uniform write access") +
            take("def firstNumeric (", "def checkedDebug (") +
            take("def checkedDebug (", "theorem debug_present") +
            take("def flagWords (", "def flagWrite") +
            take("def updateFlags (", "def noDefaultLib ("))
    names = (take("def prependNames (", "theorem prepend_reads") +
             take("def insertKeptChecked (", "theorem insertKept_reads"))
    return before.replace("namespace Previous\n", "namespace Previous\n" + rows).replace(
        "def insertNameChecked (", names + "def insertNameChecked (")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, help="rebased patchelf worktree")
    parser.add_argument("--built-editor", type=Path, help="reuse the identified candidate's build")
    args = parser.parse_args()
    root = args.root or Path(subprocess.check_output(
        ["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
    previous = root/"research/denotation/first-insertion-shared/retirement/selected/replay.py"
    common = runpy.run_path(str(previous))
    assert common["SOURCE"] == BASE
    env = common["ENV"]

    def call(argv, cwd, extra=None):
        subprocess.run(argv, cwd=cwd, env=env | (extra or {}), check=True)

    with TemporaryDirectory(prefix="patchelf-row-laws-") as temporary:
        work = Path(temporary)
        if args.built_editor:
            editor = args.built_editor.resolve(strict=True)
        else:
            editor = common["extract"](work)
            call(["patch", "-s", "-p1", "-i", HERE/"unary.patch"], work)
            call(["lake", "build", "patchelf", "Editor.DynamicPrefixProof"], editor)
            call([sys.executable, "-B", previous.parents[2]/"meaning/audit.py", editor], root)
        assert common["package"]["sha"](editor/".lake/build/bin/patchelf") == (
            "323ef799b867bd04d1be7374918c51b29c1f93984fdf5df3a065f0b031948ea1")
        original = subprocess.check_output(
            ["git", "-C", root, "show", BASE+":editor/Editor/Dynamic.lean"], text=True)
        (work/"Snapshot.lean").write_text(snapshot(original, common))
        shutil.copyfile(HERE/"Equivalence.lean", work/"Equivalence.lean")
        batteries = Path("proofs/.lake/packages/batteries/.lake/build/lib/lean")
        lib = editor/batteries if (editor/batteries).is_dir() else root/"editor"/batteries
        lean = {"LEAN_PATH": os.pathsep.join(map(str, [work, editor/".lake/build/lib/lean", lib]))}
        for module in ["Snapshot", "Equivalence"]:
            call(["lean", "-o", module+".olean", module+".lean"], work, lean)
        call(["leanchecker", "--fresh", "Equivalence"], work, lean)


if __name__ == "__main__":
    main()
