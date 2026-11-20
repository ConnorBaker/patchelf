#!/bin/sh -eu
cd "$(dirname "$0")/.."
: "${PATCHELF_BIN:=$(pwd)/../.lake/build/bin/patchelf}"
export PATCHELF_BIN
python3 - <<'PY'
from pathlib import Path
import os
import shutil
import struct
import subprocess
import tempfile

tool = os.environ["PATCHELF_BIN"]
oracle = os.environ.get("PATCHELF_C_BIN")
if not oracle or not Path(oracle).is_file(): oracle = None

def run(exe,*args):
    return subprocess.check_output([exe,*map(str,args)])

with tempfile.TemporaryDirectory() as temp:
    work = Path(temp)
    for arch in ("ppc64", "ppc64le"):
        fixture = Path("../../tests/endianness")/arch
        root = work/arch
        root.mkdir()
        src = fixture/"main"
        original = src.read_bytes()
        shutil.copyfile(fixture/"libtest.so", root/"libtest.so")
        old = run(tool,"--print-rpath",src).rstrip(b"\n")
        first,second = root/"set",root/"shrink"
        run(tool,"--set-rpath",root,"--output",first,src)
        run(tool,"--shrink-rpath","--output",second,first)
        assert run(tool,"--print-rpath","--print-needed",second) == str(root).encode()+b"\nlibtest.so\n"
        assert old+b"\0" not in first.read_bytes() and original == src.read_bytes()
        if oracle:
            assert run(oracle,"--print-rpath","--print-needed",second) == run(tool,"--print-rpath","--print-needed",second)
        # Removing the match forces the opposite filesystem-dependent outcome.
        (root/"libtest.so").unlink()
        run(tool,"--shrink-rpath","--output",second,first)
        assert run(tool,"--print-rpath",second) == b"\n"
        assert str(root).encode()+b"\0" not in second.read_bytes()

        if arch == "ppc64":
            # Shrink wins over set even when a grouped interpreter edit is
            # also requested and the input has no path to shrink.
            no_path=Path("../../tests/no-rpath-prebuild/no-rpath-s390")
            compound=root/"compound"
            run(tool,"--shrink-rpath","--set-rpath","/ignored","--set-interpreter","/x",
                "--output",compound,no_path)
            assert run(tool,"--print-interpreter","--print-rpath",compound) == b"/x\n\n"
            # Preserve a physical suffix consumer beyond the first DT_NULL.
            data=bytearray(original)
            h=struct.unpack_from(">16sHHIQQQIHHHHHH",data)
            sh=[struct.unpack_from(">IIQQQQIIQQ",data,h[6]+i*h[11]) for i in range(h[12])]
            dyn, = [s for s in sh if s[1] == 6]
            pool=sh[dyn[6]]
            off=data.index(old+b"\0",pool[4],pool[4]+pool[5])-pool[4]
            end=next(at for at in range(dyn[4],dyn[4]+dyn[5],16) if data[at:at+8]==bytes(8))
            assert end+32 <= dyn[4]+dyn[5]
            struct.pack_into(">QQ",data,end+16,1,off+1)
            alias=root/"alias"; alias.write_bytes(data)
            pstart, plen = pool[4], pool[5]
            gap = min(s[4] for s in sh if s[1] != 8 and s[4] >= pstart+plen and s[5]) - (pstart+plen)
            assert gap == 10
            for spelling in (b"/other", b"$ORIGIN/a"):
                dest = root/"set-alias"
                run(tool,"--set-rpath",spelling.decode(),"--output",dest,alias)
                out = dest.read_bytes()
                assert run(tool,"--print-rpath",dest) == spelling+b"\n"
                # Independently decode DYNAMIC and the linked STRTAB. The
                # old prefix and its post-terminator reference are intact.
                active = dict(struct.iter_unpack(">QQ",out[dyn[4]:end]))
                newpool = struct.unpack_from(">IIQQQQIIQQ",out,h[6]+dyn[6]*h[11])
                assert active[5] == newpool[3] == pool[3] and newpool[4] == pstart
                assert active[10] == newpool[5] == plen+len(spelling)+1
                assert active[29] == plen and out[pstart+plen:pstart+active[10]] == spelling+b"\0"
                assert out[pstart:pstart+plen] == data[pstart:pstart+plen]
                assert struct.unpack_from(">QQ",out,end+16) == (1,off+1)
                assert out[pstart+off+1:pstart+off+len(old)+1] == old[1:]+b"\0"
                assert len(out) == len(data) and out[h[5]:h[5]+h[9]*h[10]] == data[h[5]:h[5]+h[9]*h[10]]
            # The next byte belongs to .text. Nonzero undeclared contents at
            # the last claimed byte also deny this specific realization.
            for obstacle,spelling in (("text","$ORIGIN/ab"),("byte","$ORIGIN/a"),("entry","/other")):
                held = bytearray(data)
                if obstacle == "byte": held[pstart+plen+gap-1] = 91
                if obstacle == "entry": struct.pack_into(">Q",held,24,pool[3]+plen)
                src2=root/"held"; src2.write_bytes(held)
                dest=root/"refused"; dest.write_bytes(b"keep")
                result=subprocess.run([tool,"--set-rpath",spelling,"--output",dest,src2],capture_output=True)
                assert result.returncode != 0 and b"shared dynamic string" in result.stderr
                assert dest.read_bytes() == b"keep" and src2.read_bytes() == held
            assert alias.read_bytes() == data
PY
