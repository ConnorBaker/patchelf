"""Check exact plan migration and two physical-address observations using a built narrow comparison."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import runpy
import struct
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = "4496dd666aca5018ac0f7c544462b956111fc2de"
FIXTURE = runpy.run_path(str(HERE/"interpreter-after-pool.py"))


def run(*argv, **kw):
    return subprocess.run(argv, check=True, capture_output=True, **kw).stdout


def original(file):
    return run("git", "-C", ROOT, "show", f"{SOURCE}:{file}").decode()


def between(text, start, stop):
    return text[text.index(start):text.index(stop, text.index(start))]


def comparison(work, theory):
    single = original("theory/ElfTheory/FirstPath.lean")
    paired = original((HERE/"ElfPairExtent.lean").relative_to(ROOT))
    # Reuse the complete preceding constructors, including their private dependencies.
    src = work/"SectionMoveOriginal.lean"
    src.write_text("import ElfTheory.PairExtentProof\nimport ElfTheory.FirstPathPublication\n"
        "open ElfTheory Editor Editor.Header\nnamespace ElfTheory.FirstPath\n" +
        between(single, "private def regions ", "/-- Every original pathname").replace("def bind?", "def beforeBind?") +
        "end ElfTheory.FirstPath\nnamespace ElfPairExtent\n" +
        between(paired, "private def shapes ", "/-- Elect each original") +
        between(paired, "private def coords ", "/-- A relocated source directory") +
        between(paired, "private def commonSize ", "def locations ") +
        between(paired, "def offer (", "def Proposal.permitted").replace("def offer (", "def beforeOffer (") +
        "end ElfPairExtent\n")
    search = run("lake", "env", "printenv", "LEAN_PATH", cwd=theory).decode().strip()
    env = os.environ | {"LEAN_PATH": os.pathsep.join([str(work), search])}
    run("lean", "-o", src.with_suffix(".olean"), src, cwd=work, env=env)
    return env


def rows(data):
    base = struct.unpack_from("<I", data, 28)[0]
    stride, count = struct.unpack_from("<HH", data, 42)
    return [(base+i*stride, struct.unpack_from("<8I", data, base+i*stride)) for i in range(count)]


def check(work, theory, baseline):
    env = comparison(work, theory)
    trial = theory/".lake/build/bin/patchelf-theory"
    stock = FIXTURE["FIXTURES"]/"no-rpath-mipsel"
    path = ["--set-rpath", FIXTURE["RUNPATH"]]
    pair = path + ["--set-interpreter", FIXTURE["INTERP"]]
    witness = work/"original-pair"
    run(baseline, *pair, "--output", witness, stock)
    data = bytearray(stock.read_bytes())
    (at, old), = [orig for orig, (_, new) in zip(rows(data), rows(witness.read_bytes()))
                  if orig[1][0] == 1 and new[4] > orig[1][4]]
    struct.pack_into("<I", data, at+12, old[3]+256)
    other = work/"changed"
    other.write_bytes(data)
    comparisons = []
    for args, expected in [([], [161]), (path, [161]), (pair, [97, 161])]:
        values = []
        for name, source in [("old", stock), ("new", other)]:
            out = work/f"{len(comparisons)}-{name}"
            if args:
                run(baseline, *args, "--output", witness, source)
                run(trial, *args, "--output", out, source)
                assert out.read_bytes() == witness.read_bytes()
            else:
                out.write_bytes(source.read_bytes())
            values.append(out)
        a, b = [p.read_bytes() for p in values]
        assert len(a) == len(b) and [i for i,(x,y) in enumerate(zip(a,b)) if x != y] == expected
        comparisons.extend(values)
    run("lean", "--run", HERE/"SectionMove.lean", *comparisons, cwd=work, env=env)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("theory", type=Path, help="built narrow trial theory with section-move.patch applied")
    parser.add_argument("baseline", type=Path, help="preceding narrow trial executable")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="elf-section-move-") as directory:
        check(Path(directory), args.theory.resolve(), args.baseline.resolve())
