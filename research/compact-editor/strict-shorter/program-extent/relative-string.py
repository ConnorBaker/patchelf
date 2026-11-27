"""Test two RELATIVE addends through the original readers, ordinary setters and a native consumer."""
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
TARGET = b"$ORIGIN/B"
SOURCE = b"""#include <stdio.h>
static const char placeholder[] = "retained observation";
static const char *volatile slot = placeholder;
extern int choose(void);
int main(void) { printf("%d %s\\n",choose(),slot); }
"""


def run(*argv, **kw):
    return subprocess.run(argv, check=True, capture_output=True, **kw).stdout


def check(work):
    for name, answer in [("A",31), ("B",79)]:
        directory = work/name
        directory.mkdir()
        run("cc", "-fPIC", "-shared", "-nostdlib", "-Wl,-soname,libchoice.so", "-xc", "-", "-o",
            directory/"libchoice.so", input=f"int choose(void){{return {answer};}}".encode())
    linked = work/"linked"
    run("cc", "-fPIE", "-pie", "-Wl,--spare-dynamic-tags=6,-rpath,$ORIGIN/A", "-L"+str(work/"A"),
        "-xc", "-", "-lchoice", "-o", linked, input=SOURCE)
    raw = linked.read_bytes()
    assert raw[:6] == b"\x7fELF\x02\x01"
    machine, = struct.unpack_from("<H",raw,18)
    relative = {62: 8, 183: 1027}[machine]
    sh, = struct.unpack_from("<Q",raw,40)
    stride,count,names = struct.unpack_from("<HHH",raw,58)
    sections = [struct.unpack_from("<II4QIIQQ",raw,sh+stride*i) for i in range(count)]
    def section(name):
        return next(s for s in sections if raw[sections[names][4]+s[0]:].split(b"\0",1)[0] == name)
    pool = section(b".dynstr")
    pos = raw.index(b"$ORIGIN/A\0",pool[4],pool[4]+pool[5])+8
    va = pool[3]+pos-pool[4]
    slot = int(re.search(rb"^(\w+)\s+\w\s+slot$",run("nm",linked),re.M)[1],16)
    rela = section(b".rela.dyn")
    [row] = [p for p in range(rela[4],rela[4]+rela[5],24) if struct.unpack_from("<QQ",raw,p)==(slot,relative)]
    def write(name, data):
        f = work/name
        f.write_bytes(data)
        f.chmod(0o755)
        return f
    originals = []
    for shift, label, spelling in [(1,"slash",b"/A"),(0,"letter",b"A")]:
        data = bytearray(raw)
        struct.pack_into("<Q",data,row+16,va-shift)
        src = write(label,data)
        originals.append(src)
        assert run(src).strip() == b"31 "+spelling
        data[pos] = ord("B")
        assert run(write(label+"-in-place",data)).strip() == b"79 "+spelling.replace(b"A",b"B")
        for tool in [ROOT/"theory/.lake/build/bin/patchelf-theory",ROOT/"editor/.lake/build/bin/patchelf"]:
            out = work/(label+"-"+tool.name)
            run(tool,"--set-rpath",TARGET,"--output",out,src)
            assert run(tool,"--print-rpath",out).strip() == TARGET
            out.chmod(0o755)
            assert run(out).strip() == b"79 "+spelling
            print(label,tool.name,"selected B and retained",spelling.decode(),flush=True)
    env = {**os.environ, "LEAN_PATH":os.pathsep.join(str(ROOT/d/".lake/build/lib/lean") for d in ["theory","editor"])}
    print(run("lean","--run",HERE/"RelativeString.lean",*originals,str(pos),env=env).decode(), end="")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-relative-string-") as tmp:
        check(Path(tmp))
