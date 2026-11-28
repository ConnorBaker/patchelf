"""Rebuild the original-only ordered DEBUG certificate and run MIPSel source controls."""
import gzip
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
repo = here.parents[2]
packet = repo / "research/production-cli-parity/foreign-official-mips-pages/version-filename-origin"
source = bytearray(gzip.decompress((packet / "source.gz").read_bytes()))
r = runpy.run_path(str(here / "debug-rows.py"))
start, _, rows, _ = r["dynamic"](source)
i, = [i for i, row in enumerate(rows) if row[0] == r["DEBUG"]]
source[start+8*i:start+8*len(rows)] = source[start+8*(i+1):start+8*(len(rows)+1)]
with TemporaryDirectory(prefix="elf-ordered-source-") as tmp:
    work = Path(tmp)
    env = dict(os.environ)
    lib = ["lake", "env", "printenv", "LEAN_PATH"]
    base = subprocess.check_output(lib, cwd=repo / "theory", text=True).strip()
    env["LEAN_PATH"] = os.pathsep.join([tmp, *sys.argv[1:], base])
    def compile(path):
        shutil.copyfile(path, work / path.name)
        subprocess.run(["lean", "-DwarningAsError=true", "-o", path.stem + ".olean", path.name],
                       cwd=work, env=env, check=True)
    compile(repo / "research/compact-editor/strict-shorter/Win.lean")
    (work / "stock").write_bytes(source)
    cases = ["stock"]
    for delta in (0, 1):
        data = r["monitor"](source, 0x4007d8+delta, enroll=True)
        symtab, = [s for s in r["directory"](data, False) if r["word"](data, s+4) == 2]
        r["HALF"].pack_into(data, r["word"](data, symtab+16) + 45*16 + 14, 0xfff1)
        cases.append("tail"+str(delta))
        (work / cases[-1]).write_bytes(data)
    subprocess.run(["lean", "-DwarningAsError=true", "--run", here / "DebugSource.lean",
                    *(work / case for case in cases)], cwd=repo / "theory", env=env, check=True)
