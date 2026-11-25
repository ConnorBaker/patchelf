"""Rebuild the upstream executable, the header subscribers and the explicit zero backing."""
from pathlib import Path
import runpy
import shutil
import struct
import sys

HERE = Path(__file__).resolve().parent
headers = runpy.run_path(str(HERE.parent / "header-reader/replay.py"))


def generate(work, editor):
    work.mkdir(parents=True)
    upstream = headers["h"]
    upstream["sources"](work)
    stock = work / "stock"
    shutil.copy2(work / "vexe-lld", stock)
    data = bytearray(stock.read_bytes())
    phoff, _, rows, _ = upstream["directory"](data)
    dynamic, = [p for _, p in rows if p[0] == 2]
    index, load = next((i, p) for i, p in rows if p[0] == 1 and p[2] <= dynamic[2] < p[2]+p[5])
    assert load[6] > load[5]
    struct.pack_into("<Q", data, phoff + 56 * index + 32, load[6])
    (work / "file-backed-bss").write_bytes(data)
    shutil.copy2(HERE.parent / "header-reader/main.c", work / "vexe.c")
    for name, va in [("canonical", 0x200128), ("alias", 0x220128),
                     ("neighbor", 0x20012f), ("filesz", 0x200140)]:
        (work / "watch.S").write_text(f'.global watched\n.hidden watched\n.type watched,%object\n'
            f'.set watched,{va:#x}\n.size watched,1\n.section .note.GNU-stack,"",%progbits\n')
        built = Path("scratch/verdef-relocate/vexe-lld")
        upstream["run"]("cc", "-O0", "-no-pie", "-fno-pie", "-fuse-ld=lld", "-rdynamic",
            "-Wl,--version-script=vexe.map", "-o", built, "vexe.c", "watch.S", cwd=work)
        src = work / name
        shutil.copy2(work / built, src)
        upstream["run"](editor, "--set-rpath", upstream["REQUEST"], "--output", work / (name+"-out"), src)


if __name__ == "__main__":
    generate(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
