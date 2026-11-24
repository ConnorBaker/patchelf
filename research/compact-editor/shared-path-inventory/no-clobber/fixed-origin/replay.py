"""Recheck fixed-origin laws on the selected editor and optionally run three linked DSOs."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory, TemporaryFile

here = Path(__file__).resolve().parent
root = here.parents[4]
base = "98216382abaaaabcbb7040f9e73c85c4b45e5ca0"
batteries = "4af7237d146261353907b06a01b6f3fc06cfa067"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--batteries", type=Path, required=True, help="any Batteries checkout containing the pinned commit")
    parser.add_argument("--cases", nargs=3, type=Path, metavar=("ORIGINAL", "TERMINAL", "MOVED"))
    args = parser.parse_args()
    with TemporaryDirectory(prefix="patchelf-fixed-origin-") as tmp:
        d = Path(tmp)
        with TemporaryFile() as archive:
            subprocess.run(["git", "archive", base, "editor"], cwd=root, stdout=archive, check=True)
            archive.seek(0)
            subprocess.run(["tar", "xf", "-"], cwd=d, stdin=archive, check=True)
        editor = d / "editor"
        version = subprocess.check_output(["lean", "--version"], cwd=editor, text=True)
        assert "version 4.36.0-rc2," in version and "b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a" in version, version
        subprocess.run(["lake", "build", "Editor.DynamicPrefixProof"], cwd=editor, check=True)
        tactic = Path("Batteries/Tactic/OpenPrivate.lean")
        (d / tactic.parent).mkdir(parents=True)
        with (d / tactic).open("wb") as f:
            subprocess.run(["git", "show", f"{batteries}:{tactic}"], cwd=args.batteries, stdout=f, check=True)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [d, editor / ".lake/build/lib/lean"])))
        shutil.copyfile(editor / "lean-toolchain", d / "lean-toolchain")
        for source in [tactic, *map(Path, ["FixedOrigin.lean", "Tags.lean", "Audit.lean", "Cases.lean"])]:
            if source != tactic:
                shutil.copyfile(here / source, d / source)
            subprocess.run(["lean", "-DwarningAsError=true", "-o", source.with_suffix(".olean"), source],
                           env=env, cwd=d, check=True)
        subprocess.run(["leanchecker", "--fresh", "Audit"], cwd=d, env=env, check=True)
        if args.cases:
            got = subprocess.check_output(["lean", "-DwarningAsError=true", "--run", "Cases.lean",
                                           *[p.resolve() for p in args.cases]], cwd=d, env=env, text=True)
            print(got, end="")
            assert got == (here / "cases.log").read_text(), "linked controls differ from the recorded GNU package"


if __name__ == "__main__":
    main()
