"""Compare upstream's placement and a one-byte repair against selected readers."""
from pathlib import Path
import argparse
import json
import os
import runpy
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
common=runpy.run_path(str(HERE/"replay.py"))
run,digest=common["run"],common["digest"]
TEXT="$ORIGIN/../lib/long-directory-name"

def check(original,issued,selected,upstream,lean,lib,d):
    assert digest(original)=="0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0"
    assert digest(issued)=="39a29cc9c3e1d112035588e47c6a945c3fe74083ffaf5701320565d47ff407aa"
    assert digest(selected)==common["PARENT"]["SELECTED"]
    assert digest(upstream)=="48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
    cpp=d/"upstream"
    run(upstream,"--force-rpath","--set-rpath",TEXT,"--output",cpp,original)
    assert digest(cpp)=="824ff0e78331e902432c55d99ae64599c80c82688397fccb6c5cdaecaf627117"
    b=bytearray(issued.read_bytes())
    assert b[2048]==0
    b[2048]=53
    patch=d/"one-byte"
    patch.write_bytes(b)
    patch.chmod(0o700)
    result={}
    for f,want in [(cpp,(53,0)),(patch,(53,53))]:
        run(selected,"validate",f)
        assert run(selected,"--print-rpath",f)==TEXT
        main=subprocess.run([f]).returncode
        opened=int(run(sys.executable,"-c",
            'import ctypes,sys; print(ctypes.c_ubyte.in_dll(ctypes.CDLL(sys.argv[1]),"sampled").value)',f))
        assert (main,opened)==want
        p=subprocess.run([lean,"--run",HERE/"Probe.lean","--check",original,TEXT,f],text=True,
                         capture_output=True,env=dict(os.environ,LEAN_PATH=str(lib)))
        assert (p.returncode==0)==(f==cpp)
        result[f.name]=dict(sha256=digest(f),bytes=f.stat().st_size,linuxMain=main,glibc=opened,
                            selectedCheck=(p.stdout+p.stderr).strip(),validate=0)
    return result

if __name__=="__main__":
    p=argparse.ArgumentParser()
    for name in ["original","issued","selected","upstream","lean","lib"]:
        p.add_argument(name,type=Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="tail-placement-") as tmp:
        print(json.dumps(check(*(f.resolve() for f in vars(a).values()),Path(tmp)),indent=2))
