"""Check the frozen preparation laws, and optionally the two native warning panels."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LEDGER = HERE.parents[1] / "flag-publication/prepared-choice/native-6873e3f04/main.json.gz"
MODULES = ("Values", "Joins", "Law", "Outer", "CompactCommit", "Information", "Joined")
FROZEN = "6873e3f040aa5ef8ba8137538be337e4e7ffcfdc"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("sdk-bin", "product-lib", "cli-lib"):
        parser.add_argument(f"--{name}", required=True, type=Path)
    parser.add_argument("--native", type=Path)
    parser.add_argument("--selected-native", type=Path)
    args = parser.parse_args()
    if bool(args.native) != bool(args.selected_native):
        parser.error("supply both native binaries to replay the subprocesses")
    lib = args.product_lib.resolve()
    cli = args.cli_lib.resolve()
    sdk = args.sdk_bin.resolve()
    repo = Path(subprocess.check_output(["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
    with gzip.open(LEDGER) as stream:
        ledger = json.load(stream)
    assert ledger["source"] == FROZEN
    for module, info in ledger["modules"].items():
        base = (cli if module.startswith("Cli.") else lib) / module.replace(".", "/")
        for suffix, expected in info["facets"].items():
            assert digest(Path(str(base) + suffix)) == expected, (module, suffix)
    assert digest(sdk / "lean") == ledger["sdk"]["lean"]
    with tempfile.TemporaryDirectory(prefix="elf-publication-laws-") as location:
        work = Path(location)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (work, cli, lib))),
                   PATH=str(sdk) + os.pathsep + os.environ["PATH"])
        for module in MODULES:
            name = f"{module}.lean"
            shutil.copyfile(HERE / name, work / name)
            subprocess.run(["lean", "-DwarningAsError=true", "-DmaxHeartbeats=200000",
                            "-o", f"{module}.olean", name], cwd=work, env=env, check=True)
            subprocess.run(["leanchecker", module], cwd=work, env=env, check=True)
        subprocess.run(["lean", "-DwarningAsError=true", "-DmaxHeartbeats=200000", HERE / "Audit.lean"],
                       cwd=work, env=env, check=True)
        if args.native:
            assert digest(args.native) == ledger["native"]
            subprocess.run(["python3", HERE / "warnings.py", work, repo,
                            args.native.resolve(), args.selected_native.resolve()], check=True)
            assert json.loads((work / "warnings.json").read_text()) == json.loads((HERE / "warnings.json").read_text())
            for case in ("mold", "mold-12", "rel-short", "both"):
                subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "WarningProbe.lean",
                                work / case, work / f"out-6873-{case}-pipe", "/lib/" + "r" * 200],
                               cwd=work, env=env, check=True)


if __name__ == "__main__":
    main()
