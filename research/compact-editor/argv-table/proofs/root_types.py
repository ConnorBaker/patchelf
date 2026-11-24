"""Print each of the 33 registered type fingerprints from a built proof package."""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("editor", type=Path)
    args = parser.parse_args()
    signatures = Path(__file__).resolve().parents[2] / "plain-output/file-action/Signatures.lean"
    source = signatures.read_text().replace(
        '    signatures := signatures ++',
        '    let rendered := toString (repr info.type)\n'
        '    let hash ← IO.Process.run { cmd := "sha256sum" } (some rendered)\n'
        '    IO.println s!"{root} {rendered.utf8ByteSize} {hash.trimAscii}"\n'
        '    signatures := signatures ++',
    )
    with TemporaryDirectory() as directory:
        probe = Path(directory) / "RootTypes.lean"
        probe.write_text(source)
        subprocess.run(["lake", "-d", "proofs", "env", "lean", str(probe)],
                       cwd=args.editor, check=True)


if __name__ == "__main__":
    main()
