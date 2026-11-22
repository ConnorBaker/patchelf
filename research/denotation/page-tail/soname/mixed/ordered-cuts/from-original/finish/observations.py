"""Re-elect the actual cut and normal file command on both widths and spelling lengths."""
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tarfile
import tempfile

HERE=Path(__file__).resolve().parent
ORDERED=HERE.parent.parent
REQUEST="$ORIGIN/../lib/long-directory-name"

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def observe(sdk, env):
    reports={}
    with tempfile.TemporaryDirectory(prefix="elf-cut-finish-cases-") as tmp:
        home=Path(tmp)
        with tarfile.open(ORDERED.parent/"fixtures.tar.gz") as tar:
            base=tar.extractfile("base").read()
        assert hashlib.sha256(base).hexdigest()=="0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0"
        for width in (1,8):
            src=home/f"width{width}"
            data=bytearray(base)
            data[0xf0+24+4]=17
            struct.pack_into("<HQQ",data,0xf0+24+6,8,0x400210,width)
            src.write_bytes(data)
            src.chmod(0o755)
            for request in (REQUEST,"x"*255):
                stem=home/f"{width}-{len(request)}"
                def invoke(args):
                    return subprocess.check_output([sdk/"lean","-DwarningAsError=true","--run",*args],
                                                   cwd=home,env=env,text=True)
                readings=invoke([HERE/"FinishControls.lean",src,stem,request]).splitlines()
                dest=stem.with_suffix(".public")
                invoke([ORDERED.parent/"Run.lean","--output",dest,"--set-rpath",request,src])
                valid=invoke([ORDERED.parent/"Run.lean","validate",dest]).strip()
                objects=[]
                for f in [src,dest]:
                    library="ctypes.c_uint8" if width==1 else "ctypes.c_uint64"
                    program=("import ctypes,sys;s=ctypes.CDLL(sys.argv[1]);"
                             f"print({library}.in_dll(s,'_start').value,ctypes.c_uint8.in_dll(s,'sampled').value)")
                    f.chmod(0o755)
                    ret=subprocess.run([f],timeout=10).returncode
                    vals=subprocess.check_output([sys.executable,"-IS","-c",program,f],text=True,timeout=10).strip()
                    objects.append([ret,vals])
                assert objects==[[53,"44 0"],[53,"44 0"]],objects
                # The source object exports the little-endian word at the former DT_STRSZ value.
                words = {label: struct.unpack_from("<Q", path.read_bytes(), 0x210)[0]
                         for label, path in [("original", src), ("encoded", stem.with_suffix(".encoded")),
                                             ("restored", stem.with_suffix(".restored")), ("normal", dest)]}
                expected = 300 if len(request)==255 and width==1 else 44
                assert words==dict(original=44, encoded=expected, restored=expected, normal=expected), words
                reports[stem.name]={"source":digest(src),"request":request,"encoded":digest(stem.with_suffix(".encoded")),
                                    "restored":digest(stem.with_suffix(".restored")),"normal":digest(dest),
                                    "wordAt528":words,"size":dest.stat().st_size,"validate":valid,"controls":readings,"process":objects}
    return reports
