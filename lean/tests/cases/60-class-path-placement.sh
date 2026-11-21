#!/bin/sh -eu
cd "$(dirname "$0")/.."
: "${PATCHELF_BIN:=$(pwd)/../.lake/build/bin/patchelf}"
export PATCHELF_BIN
python3 - <<'PY'
from pathlib import Path
import os
import struct
import subprocess
import tempfile

tool = os.environ["PATCHELF_BIN"]
oracle = os.environ.get("PATCHELF_C_BIN")
if not oracle or not Path(oracle).is_file(): oracle = None
sources = sorted(Path("../../tests/no-rpath-prebuild").glob("no-rpath-*"))
assert len(sources) == 16
path = b"/foo:/bar:/xxxxxxxxxxxxxxx"
interp = b"/lib/ld-linux-aarch64.so.1"

class Image:
    def __init__(self, data):
        self.data = data
        self.wide = data[4] == 2
        self.order = ">" if data[5] == 2 else "<"
        h = self.unpack("16sHHIQQQIHHHHHH" if self.wide else "16sHHIIIIIHHHHHH", 0)
        self.pht, self.sht = h[5], h[6]
        self.ph = []
        for i in range(h[10]):
            p = self.unpack("IIQQQQQQ" if self.wide else "IIIIIIII",self.pht+i*h[9])
            self.ph.append(p if self.wide else (p[0],p[6],p[1],p[2],p[3],p[4],p[5],p[7]))
        self.sh = [self.unpack("IIQQQQIIQQ" if self.wide else "IIIIIIIIII", self.sht+i*h[11])
                   for i in range(h[12])]
        names = self.sh[h[13]]
        self.names = [self.cstr(names[4]+s[0]) for s in self.sh]

    def unpack(self, fmt, at):
        return struct.unpack_from(self.order+fmt, self.data, at)

    def cstr(self, offset):
        return self.data[offset:self.data.index(0,offset)]

    def section(self, name):
        return self.sh[self.names.index(name)]

    def mapped(self, addr, size):
        offsets = [p[2]+addr-p[3] for p in self.ph if p[0] == 1
                   and p[3] <= addr and addr+size <= p[3]+min(p[5],p[6])]
        assert len(offsets) == 1
        return offsets[0]

    def interp(self):
        (p,) = [p for p in self.ph if p[0] == 3]
        assert self.mapped(p[3],p[5]) == p[2] == self.section(b".interp")[4]
        return self.cstr(p[2])

    def dynamic(self):
        (p,) = [p for p in self.ph if p[0] == 2]
        assert self.mapped(p[3],p[5]) == p[2] == self.section(b".dynamic")[4]
        rows = []
        for at in range(p[2],p[2]+p[5],16 if self.wide else 8):
            tag,val = self.unpack("QQ" if self.wide else "II",at)
            if tag == 0: break
            rows.append((tag,val))
        else: raise AssertionError("unterminated dynamic segment")
        (addr,) = [v for k,v in rows if k == 5]
        (size,) = [v for k,v in rows if k == 10]
        pool = self.mapped(addr,size)
        assert (addr,pool,size) == self.section(b".dynstr")[3:6]
        return [(k,self.cstr(pool+v) if k in (1,14,15,29) else v) for k,v in rows]

    def owned_symbols(self):
        result = []
        for s in self.sh:
            if s[1] not in (2,11): continue
            for at in range(s[4],s[4]+s[5],s[9]):
                sym = self.unpack("IBBHQQ" if self.wide else "IIIBBH",at)
                _,value,size,_,_,idx = (sym[0],sym[4],sym[5],sym[1],sym[2],sym[3]) if self.wide else sym
                if idx < len(self.sh) and self.names[idx] in (b".dynstr",b".interp"):
                    result.append((idx,value-self.sh[idx][3],size))
        return result

def run(*args):
    return subprocess.check_output([str(a) for a in args])

with tempfile.TemporaryDirectory() as temp:
    root = Path(temp)
    for n,src in enumerate(sources):
        old = Image(src.read_bytes())
        out = root/f"out{n}"
        op = ["--page-size","4096","--set-interpreter",interp.decode(),"--set-rpath",path.decode()]
        run(tool,*op,"--output",out,src)
        new = Image(out.read_bytes())
        assert new.interp() == interp and new.owned_symbols() == old.owned_symbols(), src
        source = [(k,v) for k,v in old.dynamic() if k not in (5,10)]
        target = [(k,v) for k,v in new.dynamic() if k not in (5,10)]
        # Existing LE64 legacy fallbacks can place the new row before the
        # source rows, so check stable retained order and requested meaning.
        assert [(k,v) for k,v in target if k != 29] == source and [v for k,v in target if k==29] == [path],src
        assert new.names == old.names
        # No source code or loaded initializers are available as allocation slack.
        for name in (b".text", b".rodata", b".data", b".got", b".got.plt", b".eh_frame"):
            if name in old.names:
                a,b = old.section(name),new.section(name)
                assert a[3]==b[3] and old.data[a[4]:a[4]+a[5]]==new.data[b[4]:b[4]+b[5]],(src,name)
        if oracle:
            reference = root/f"cpp{n}"
            run(oracle,*op,"--output",reference,src)
            assert run(oracle,"--print-interpreter","--print-rpath","--print-needed",out) == run(
                oracle,"--print-interpreter","--print-rpath","--print-needed",reference)
        assert old.data == src.read_bytes()

    # An earlier edit in a grouped request may fit even when the later RPATH
    # insert fails. Preserve the entire input and avoid creating the output.
    src = next(p for p in sources if p.name == "no-rpath-s390")
    original = Image(src.read_bytes())
    (dyn,) = [s for s in original.ph if s[0] == 2]
    for defect in ("residual", "mapping"):
        raw = bytearray(original.data)
        if defect == "residual":
            stop = next(at for at in range(dyn[2],dyn[2]+dyn[5],8)
                        if original.unpack("II",at)[0] == 0)
            struct.pack_into(">I", raw, stop+4, 7)
        else:
            i = original.ph.index(dyn)
            struct.pack_into(">I", raw, original.pht+i*32+4, dyn[2]+8)
        bad,out = root/(defect+".in"),root/(defect+".out")
        bad.write_bytes(raw)
        r = subprocess.run([tool,"--set-interpreter","/x","--set-rpath","/new",
                            "--output",out,bad],capture_output=True)
        assert r.returncode != 0 and not out.exists() and bad.read_bytes() == raw,(defect,r)

    # A trailer has no section or program-table owner. The file transport
    # moves it intact, even on inputs that require fresh physical backing.
    trailer = b"EXTERNAL-PAYLOAD\0\xff"
    src = root/"trailer.in"
    src.write_bytes(original.data+trailer)
    out = root/"trailer.out"
    run(tool,"--set-rpath","/new","--output",out,src)
    assert out.read_bytes().endswith(trailer)

    native = root/"native"
    subprocess.run([os.environ.get("CC","cc"), "-x","c","-","-o",native],
                   input=b'#include <stdio.h>\nint main(void){puts("ok");}\n',check=True)
    plain, debug, grouped = (root/name for name in ("native-path","native-debug","native-grouped"))
    set_path = ["--set-rpath",path.decode()]
    run(tool,*set_path,"--output",plain,native)
    native_run = subprocess.run([tool,"--debug",*set_path,"--output",debug,native],
                                check=True,capture_output=True)
    assert b"processing " in native_run.stderr, native_run.stderr
    assert plain.read_bytes() == debug.read_bytes()

    # Combining interpreter and path placement exercises the class-indexed writer.
    designated = Image(native.read_bytes()).interp()
    class_run = subprocess.run([tool,"--debug","--set-interpreter",designated.decode(),*set_path,
                                "--output",grouped,native],check=True,capture_output=True)
    assert b"using class-indexed DYNAMIC path realization" in class_run.stderr, class_run.stderr
    for target in (plain,debug,grouped):
        image = Image(target.read_bytes())
        assert image.interp() == designated and image.dynamic().count((29,path)) == 1
        assert run(target) == run(native) == b"ok\n"
PY
