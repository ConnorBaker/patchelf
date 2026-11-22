"""Check every declaration in the changed product module and the three migration modules."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
TEMPLATE = HERE.parents[1] / "returned-file" / "Audit.lean"


def check(sdk, search, imports):
    source = TEMPLATE.read_text().replace("import Applied", "import " + imports[-1])
    lines = source.splitlines()
    names = ", ".join("`" + name for name in imports)
    matches = [i for i, line in enumerate(lines) if line.startswith("  let ns := ")]
    assert len(matches) == 1
    lines[matches[0]] = f"  let ns := [{names}]"
    with tempfile.TemporaryDirectory(prefix="reader-axioms-") as directory:
        file = Path(directory) / "AuditReader.lean"
        file.write_text("\n".join(lines) + "\n")
        process = subprocess.run(
            [sdk / "lean", "-DwarningAsError=true", "-DmaxHeartbeats=200000", file],
            env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search))),
            check=True,
            text=True,
            stdout=subprocess.PIPE,
        )
        return process.stdout.strip()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ["sdk", "migration", "old", "new"]:
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    print("migration:", check(args.sdk, [args.migration, args.old], ["Candidate", "TrialCore", "AllModes"]))
    print("actual reader:", check(args.sdk, [args.new], ["Patchelf.Elf.PathSymbolNames"]))
