"""Recompile three physical source qualifiers against the pinned normal 799 library."""
import argparse
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
base = here.parent
sys.path.insert(0, str(base))
from replay import prepare, roots, slots

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ["sdk", "library", "cli-library", "fixtures"]:
        parser.add_argument("--" + arg, required=True, type=Path)
    parser.add_argument("--timing", action="store_true")
    opts = parser.parse_args()
    sdk = opts.sdk.resolve() / "bin"
    original = opts.fixtures.resolve()
    fixture_names = ["free.elf", "occupied.elf", "provider.elf.occupied", "provider.elf.prepared"]
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        files = [original / name for name in fixture_names]
        free = files[0].read_bytes()
        for name in ["cache", "split-different", "split-order", "two-active", "watch-high", "watch-low"]:
            path = t / name
            path.write_bytes(prepare(free, name))
            files.append(path)
        empty = bytearray(free)
        _, pos, extent = roots(empty)
        [(where, _, _)] = slots(empty, pos, extent)
        struct.pack_into("<I", empty, where + 4, 0)
        (t / "empty.elf").write_bytes(empty)
        def run(variant, exe, *args, extra=None):
            d = t / variant
            env = dict(os.environ, PATH=str(sdk) + os.pathsep + os.environ["PATH"],
                       LEAN_PATH=os.pathsep.join(map(str, [d, opts.library.resolve(),opts.cli_library.resolve()])))
            env.update(extra or {})
            return subprocess.check_output([sdk / exe, *args], text=True, cwd=d, env=env)
        for variant in ["prior", "natural", "structural"]:
            d = t / variant
            d.mkdir()
            names = ["Frame", "MipsRowScan"]
            if variant != "prior":
                names += ["TagLaw"]
            if variant == "structural":
                names += ["IndexedRow", "WindowRows"]
            names += ["TableMode", "OriginalTables"]
            if variant != "prior":
                names += ["Admission"]
            for name in names:
                file = name + ".lean"
                src = next(p for p in [here / variant / file, here / file, base / file] if p.is_file())
                shutil.copyfile(src, d / file)
                run(variant, "lean", "-DwarningAsError=true", "-o", name + ".olean", file)
            run(variant, "leanchecker", "OriginalTables")
            if variant != "prior":
                run(variant, "leanchecker", "Admission")
            assert run(variant, "lean", "--run", "OriginalTables.lean", *files) == (base / "tables.log").read_text()
            shutil.copyfile(here / "Counted.lean", d / "Counted.lean")
            result = "".join(run(variant, "lean", "Counted.lean",extra={"MODE_ORIGINAL":str(p)}) for p in [files[0],t/"empty.elf"])
            assert result == (here / "counted.log").read_text()
            if opts.timing:
                for name in ["Bench", "BenchRun"]:
                    shutil.copyfile(here / (name + ".lean"), d / (name + ".lean"))
                run(variant, "lean", "-o", "Bench.olean", "Bench.lean")
        if opts.timing:
            cases = files[:4] + [t / "split-order"]
            for variant in ["prior", "natural", "structural", "structural", "natural", "prior"]:
                print(variant, run(variant, "lean", "BenchRun.lean",extra={"MODE_BENCH_FILES":os.pathsep.join(map(str,cases))}).strip())
        print("All three source qualifiers passed the physical table and counted-byte controls.")
if __name__ == "__main__":
    main()
