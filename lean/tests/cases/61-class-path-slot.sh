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
            dest=root/"refused"
            result=subprocess.run([tool,"--set-rpath","/other","--output",dest,alias],capture_output=True)
            assert result.returncode != 0 and b"shared dynamic string" in result.stderr
            assert not dest.exists() and alias.read_bytes()==data
PY
