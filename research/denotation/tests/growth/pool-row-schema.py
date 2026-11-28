"""Compare the section projection of the directory interpreter and the narrow public binder."""
import argparse
from pathlib import Path
import re
import runpy
import subprocess
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
repo = here.parents[3]
header = "editor/Editor/Header.lean"
previous = "8c8fe7e91"


def run(*args, cwd=None):
    return subprocess.run(args, cwd=cwd, check=True, capture_output=True).stdout


def check_projection(work, product):
    original = run("git", "show", f"{previous}:{header}", cwd=repo)
    dest = work/header
    dest.parent.mkdir(parents=True)
    dest.write_bytes(original)
    run("git", "apply", "--include=" + header, here/"pool-row-schema.patch", cwd=work)
    # Take the narrow constructor's actual three scalar assignments, including their order.
    binder = (product/"editor/Editor/SectionSymbols.lean").read_text().split("def sectionBinding ", 1)[1]
    field, coords = re.search(r"  (let field [^\n]+)\n  return \((.+?), ← sectionSymbolFields ", binder, re.S).groups()
    law = f"""
namespace Editor.Header
private def coordinates (f : Format) (s : Entry) (pos va size : Nat) : Writes :=
  {field}
  {coords}

example (f : Format) (s : Entry) (pos va size : Nat) :
    f.rowChanges false s (s.bound pos va size) = coordinates f s pos va size := by
  by_cases a : s.file.pos = pos <;> by_cases b : s.va = va <;> by_cases c : s.file.len = size <;>
    simp [Format.rowChanges,rowFields,coordinates,Format.putWord,a,b,c,StateT.run,
      bind,StateT.bind,pure,StateT.pure,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet]
end Editor.Header
"""
    with dest.open("a") as output:
        output.write(law)
    run("lake", "env", "lean", dest, cwd=product/"theory")


if __name__ == "__main__":
    opts = argparse.ArgumentParser(description=__doc__)
    opts.add_argument("--product", type=Path, default=repo, help="checkout containing the narrow binding and a built theory")
    args = opts.parse_args()
    product = args.product.resolve()
    with TemporaryDirectory(prefix="elf-pool-schema-") as scratch:
        work = Path(scratch)
        check_projection(work, product)
        gap = runpy.run_path(str(here/"pool-gap-next.py"))
        source = gap["common"]["build"](work)
        tool = product/"theory/.lake/build/bin/patchelf-theory"
        out = gap["common"]["published"](tool, source, ["--set-rpath", gap["path"]], "first.so")
        print(run("lake", "env", "lean", "--run", here/"PoolSectionAssignments.lean", out,
                  cwd=product/"theory").decode().strip())
