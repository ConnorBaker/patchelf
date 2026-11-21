"""Rebuild the two class-path cones with a pinned SDK and complete 678 donor."""
import argparse
import gzip
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

def main():
    parser = argparse.ArgumentParser()
    for name in ("repo", "sdk-bin", "base"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    repo, sdk, base = (p.resolve() for p in (args.repo, args.sdk_bin, args.base))
    here = Path(__file__).resolve().parent
    def git_blob(revision, name):
        return subprocess.check_output(["git", "-C", repo, "show", f"{revision}:{name}"])
    with tempfile.TemporaryDirectory() as scratch:
        w = Path(scratch)
        for name in ("proposal.patch", "ElectionLaws.lean", "Cases.lean"):
            shutil.copyfile(here / name, w / name)
        roster = w / "roster.json"
        roster.write_bytes(git_blob("cea25e97d", "research/production-cli-parity/foreign-official-mips-pages/residual-consumers/backing-insertion/source-geometry/field-image/bindings.json"))
        original = gzip.decompress(git_blob("73ea49ca", "research/production-cli-parity/mips-runtime-debug/selected-name-rights/fixtures/occupied-needed.elf.gz"))
        assert original[2008] == 1
        (w / "occupied.elf").write_bytes(original)
        (w / "free.elf").write_bytes(original[:2008] + bytes(1) + original[2009:])
        for script, extra in (
            ("generate.py", [repo]),
            ("build.py", [repo, base, roster, sdk]),
            ("bound.py", [sdk, repo]),
            ("cases.py", [sdk, w / "free.elf", w / "occupied.elf"]),
            ("cost.py", [repo]),
        ):
            subprocess.run([sys.executable, here / script, w, *extra], check=True)
        for name in ("cases.json", "cost.json"):
            assert json.loads((w/name).read_bytes()) == json.loads((here/name).read_bytes())
        def bindings(path):
            return json.loads(gzip.decompress(path.read_bytes()))
        assert bindings(w/"product-bindings.json.gz") == bindings(here/"product-bindings.json.gz")

if __name__ == "__main__":
    main()
