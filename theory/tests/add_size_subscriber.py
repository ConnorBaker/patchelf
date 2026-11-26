"""ADD with a linked pointer to an original DT_STRSZ byte."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

from remove_needed import geometry
from table_extent import COMMAND, ENV, THEORY, run, tags


def package(root, offset):
    src = root / "main"
    run("cc", "-fPIE", "-pie", "-Wl,-rpath,$ORIGIN,--spare-dynamic-tags=5",
        "-DOFFSET=" + str(offset), "-x", "c", "-", "-o", src, input=b"""
#include <elf.h>
#include <stdio.h>
extern Elf64_Dyn _DYNAMIC[];
static const unsigned char *volatile subscriber = (const unsigned char *)_DYNAMIC + OFFSET;
int main(void) { printf("%u\\n", *subscriber); }
""")
    _, dyn, fields, _ = geometry(src.read_bytes())
    size, cell = next((size, cell) for tag, size, cell in fields if tag == 10)
    return src, size, cell - dyn[4], dyn[3]


def exercise(tool, root):
    name = "new.so"
    run("cc", "-nostdlib", "-shared", "-fPIC", "-Wl,-soname," + name,
        "-x", "c", "-", "-o", root / name, input=b"int added(void){return 42;}")
    _, _, delta, _ = package(root, 0)
    rows = []
    for byte in (0, 1):
        src, size, position, va = package(root, delta + byte)
        assert position == delta
        relocs = run("readelf", "-rW", src).stdout.splitlines()
        addr = next(line.split()[0] for line in run("nm","-an",src).stdout.splitlines()
                    if line.split()[-1:] == [b"subscriber"])
        assert any(line.split()[0] == addr and b"RELATIVE" in line and
                   int(line.split()[-1],16) == va+delta+byte for line in relocs if b"RELATIVE" in line)
        original = run(src).stdout
        assert original == f"{(size >> (8 * byte)) & 255}\n".encode()
        out = root / "result"
        out.write_bytes(b"unchanged output")
        out.chmod(0o755)
        proc = subprocess.run([tool, "--add-needed", name, "--output", out, src], env=ENV, capture_output=True)
        if tool == COMMAND:
            witness = subprocess.run(["lake","env","lean","--run","tests/AdditionSource.lean",src,name],
                                     env=ENV,cwd=THEORY,capture_output=True)
            assert witness.returncode in (0,1) and (witness.returncode != 0 or proc.returncode == 0)
            if byte == 1:
                assert witness.returncode == 0, witness.stderr
        if proc.returncode:
            assert out.read_bytes() == b"unchanged output"
            rows.append((byte, int(original), None))
            continue
        assert tags(out)[0] == [name.encode(), *tags(src)[0]]
        rows.append((byte, int(original), int(run(out).stdout)))
    return rows


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-add-size-reader-") as tmp:
        result = exercise(COMMAND, Path(tmp))
        print(result, flush=True)
        assert all(old == final for _, old, final in result if final is not None)
        assert result[1][2] == result[1][1]
