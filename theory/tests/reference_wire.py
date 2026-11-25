"""Run from theory with the pinned Lake on PATH. The fixture is native little-endian ELF64."""
from pathlib import Path
import os
import re
import struct
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

THEORY = Path(__file__).resolve().parents[1]


def check(work):
    def run(*args, **kwargs):
        return sp.run(args, cwd=work, env={"PATH":os.environ["PATH"], "LC_ALL":"C"}, capture_output=True, check=True, **kwargs)

    for name, answer in (("libold.so",31),("libnew.so",79)):
        run("cc","-shared","-fPIC","-nostdlib",f"-Wl,-soname,{name}","-x","c","-","-o",name,
            input=f"int answer(void) {{ return {answer}; }}".encode())
    run("cc","-shared","-fPIC","-nostdlib","-Wl,-soname,fixture-libnew.so,-rpath,$ORIGIN",
        "-x","c","-","-L.","-lold","-o","requester.so",
        input=b"extern int answer(void); int call(void) { return answer(); }")
    src = work/"requester.so"
    data = src.read_bytes()
    assert data[:6] == b'\x7fELF\x02\x01'
    phoff, = struct.unpack_from("<Q",data,32)
    stride, count = struct.unpack_from("<HH",data,54)
    ph = [struct.unpack_from("<IIQQQQQQ",data,phoff+i*stride) for i in range(count)]
    dyn, = [p for p in ph if p[0] == 2]
    entries = []
    for pos in range(dyn[2],dyn[2]+dyn[5],16):
        tag, val = struct.unpack_from("<QQ",data,pos)
        if tag == 0: break
        entries.append((tag,val,pos+8))
    def field(tag):
        hit, = [(val,pos) for t,val,pos in entries if t==tag]
        return hit
    original, operand = field(1)
    va = field(5)[0]
    size = field(10)[0]
    segment, = [p for p in ph if p[0]==1 and p[3]<=va and va+size<=p[3]+p[5]]
    off = segment[2]+va-segment[3]
    run("objcopy","--dump-section",".dynstr=pool",src,"section-check.so")
    pool = (work/"pool").read_bytes()
    assert pool == data[off:off+size] and pool[original:].split(b'\0',1)[0] == b'libold.so'
    def select(name):
        return sp.run(["lake","env","lean","--run","tests/ReferenceWire.lean",work/"pool",str(original),name],
                      cwd=THEORY, capture_output=True, text=True)
    def observe(file, name, answer):
        tags = run("readelf","-dW",file).stdout
        assert re.findall(rb'\(NEEDED\).*?\[(.*?)\]', tags) == [name.encode()]
        assert run(sys.executable,"-c","import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).call())",file).stdout == f"{answer}\n".encode()
    observe(src,"libold.so",31)
    missing = select("libabsent.so")
    assert missing.returncode == 1 and not missing.stdout and not missing.stderr, missing
    found = select("libnew.so")
    assert found.returncode == 0 and not found.stderr, found
    selected = int(found.stdout.strip())
    assert pool[selected-8:selected+10] == b'fixture-libnew.so\0'
    output = work/"relocated.so"
    wire = bytearray(data)
    struct.pack_into("<Q",wire,operand,selected)
    output.write_bytes(wire)
    observe(output,"libnew.so",79)
    print(f"DT_NEEDED index {original} -> {selected}, call 31 -> 79; libabsent.so refused")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-reference-wire-") as tmp:
        check(Path(tmp))
