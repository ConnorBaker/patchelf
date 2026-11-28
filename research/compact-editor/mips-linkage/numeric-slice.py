"""Recover the frozen DEBUG-only import experiment from the original report's Git objects."""
import argparse
import gzip
import hashlib
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BASE = "b8efbf7d2696a053f38317c39cd34de44a2a004f"
# Connected declaration blocks from Lean's ConstantInfo.getUsedConstantsAsSet, with their clients' proofs.
BLOCKS = [(18,27),(33,36),(43,49),(53,133),(144,144),(199,326),(330,511),(680,871),
          (893,1021),(1104,1105),(1274,1278),(1332,1380),(1408,1409),(1498,1823)]
PUBLIC = set("""
E Image Image.alphaPLT Image.classicPLT Image.classicPPC Image.classicReferent Image.has Image.hashExtent
Image.hashQuery Image.itaniumPLT Image.linkageWords Image.mipsGOT Image.placementReads Image.ppc32ABI
Image.relativeReads Image.relativeReferent Image.relocationQuery Image.relocationReads Image.relocations
Image.value Row backing effectiveRead geometryLoad geometryOwners geometryQuery hasProgram image imageAt
moveTable objectQuery rowPermission rowsAt sourcePages unique
""".split())


def checked(data, digest):
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"expected SHA-256 {digest}")
    return data


def recover(tree):
    # Limit exports to the two Lean projects. No Git metadata or compiled artifacts are copied.
    with subprocess.Popen(["git", "archive", BASE, "editor", "theory"], cwd=ROOT, stdout=subprocess.PIPE) as git:
        subprocess.run(["tar", "-x", "-C", tree], stdin=git.stdout, check=True)
        if git.wait():
            raise RuntimeError("git archive failed")
    changes = gzip.decompress((HERE / "debug-first-combined.patch.gz").read_bytes())
    for patch in [checked(changes, "1bfcd966b0105fed4d28c6adfb3c8e09663f8d3f67fe17d15c029db9695929b2"),
                  (HERE / "selected-debug-entry.patch").read_bytes()]:
        subprocess.run(["git", "apply", "--no-index", "-"], cwd=tree, input=patch, check=True)
    broad = tree / "editor/Editor/Dynamic.lean"
    source = checked(broad.read_bytes(), "a086a0a7510f02bda54c47a6acb46bb85480eaeebdef467642a3de069fe1e5b2")
    def project(chosen):
        out = []
        for i, line in enumerate(source.decode().splitlines(), 1):
            in_block = any(a <= i <= b for a,b in BLOCKS)
            shared = line.startswith(("import ", "open ", "namespace ", "end Editor.Dynamic"))
            if shared or in_block == chosen:
                if chosen:
                    line = re.sub(r"^private (def|abbrev|structure|theorem|inductive) ([\w.?'!]+)",
                                  lambda m: m[0].removeprefix("private ") if m[2] in PUBLIC else m[0], line)
                out.append(line)
            elif out and out[-1]:
                out.append("")
        return re.sub(r"\n{3,}", "\n\n", "\n".join(out) + "\n")
    numeric = broad.with_name("DynamicNumeric.lean")
    numeric.write_text(project(True))
    checked(numeric.read_bytes(), "4226d796d09990cde45463a8cb61d992c233f7edcb758a481e89948200864c06")
    broad.write_text("import Editor.DynamicNumeric\n"+project(False))
    # Sixteen historical source proofs name private definitions by their original module.
    fields = {f"Image.{name}" for name in "mk ss ps metadata load dynamic pointer length active strtab pool".split()}
    fields.update(f"Row.{name}" for name in "mk tag value operand".split())
    moved = set(re.findall(r"^private (?:def|abbrev|structure|theorem) ([\w.?'!]+)", numeric.read_text(), re.M))
    def imports(match):
        names = match[1].split()
        public = [n for n in names if n in PUBLIC | fields]
        new = [n for n in names if n not in public and n in moved]
        old = [n for n in names if n not in public + new]
        if not public and not new:
            return match[0]
        return "\n".join((["open Editor.Dynamic"] if public else []) +
                         (["open private "+" ".join(new)+" from Editor.DynamicNumeric"] if new else []) +
                         (["open private "+" ".join(old)+" from Editor.Dynamic"] if old else []))
    for proof in (tree / "editor/proofs").glob("*.lean"):
        proof.write_text(re.sub(r"^open private ([\w.?'! ]+(?:\n +[\w.?'! ]+)*) from Editor\.Dynamic$",
                                imports, proof.read_text(), flags=re.M))
    entry = tree / "theory/ReplacementCmd.lean"
    entry.write_text(entry.read_text().replace("import Editor.Dynamic\n", "import Editor.DynamicNumeric\n"))
    for p in [numeric,broad,entry]:
        b = p.read_bytes()
        print(p.relative_to(tree),len(b.splitlines()),len(b),hashlib.sha256(b).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tree", type=Path, help="keep reconstructed compiler input in this new directory")
    args = parser.parse_args()
    if args.tree:
        args.tree.mkdir()
        recover(args.tree.resolve())
    else:
        with TemporaryDirectory(prefix="elf-numeric-slice-") as temp:
            recover(Path(temp))
