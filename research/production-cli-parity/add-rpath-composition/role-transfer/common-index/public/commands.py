"""Compare the actual recovered ADD, exact role readings and relocated glibc lookup."""
import importlib.util
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("common", HERE.parent / "replay.py")
common = importlib.util.module_from_spec(spec)
spec.loader.exec_module(common)
sha = common.base.sha
sections = common.base.fixture.sections

def controls(work, sdk, lib, main, selected, upstream):
    d = work / "original"
    common.generate(d)
    # Move only the named .dynstr reader to an independent physical copy.
    # Give its old path a distinct spelling while its stored index 44 stays $ORIGIN:x.
    data = (d / "aligned").read_bytes()
    sh = sections(data)
    pool = sh[".dynstr"][2]
    strings = bytearray(data[pool[4]:pool[4]+pool[5]])
    assert strings[65:73] == b"$ORIGIN\0"
    strings[66] = ord("N")
    (d / "namedpool").write_bytes(strings)
    sp.run(["objcopy","--rename-section",".dynstr=.rtpool",d/"aligned",d/"renamed"],check=True)
    sp.run(["objcopy","--add-section",f".dynstr={d/'namedpool'}",d/"renamed",d/"third"],check=True,capture_output=True)
    third = bytearray((d/"third").read_bytes())
    i = sections(third)[".dynstr"][1]
    struct.pack_into("<IQQ",third,i+4,3,0,0)
    sh = sections(third)
    struct.pack_into("<I",third,sh[".dynamic"][1]+40,sh[".linked_names"][0])
    (d/"third").write_bytes(third)
    # Present an actual dynamic version-definition count tag in the former first terminator.
    tagged = bytearray(data)
    dyn = sections(data)[".dynamic"][2]
    end = next(i for i in range(dyn[4],dyn[4]+dyn[5],16) if struct.unpack_from("<Q",data,i)[0]==0)
    assert end+32<=dyn[4]+dyn[5] and struct.unpack_from("<Q",data,end+16)[0]==0
    struct.pack_into("<QQ",tagged,end,0x6ffffffd,0)
    (d/"verdefnum").write_bytes(tagged)
    base_env = {k:v for k,v in os.environ.items() if k not in ("LD_LIBRARY_PATH","LD_PRELOAD","LD_AUDIT","PATCHELF_DEBUG")}
    env = base_env | {"LEAN_PATH":str(lib),"PATH":str(sdk)+os.pathsep+base_env["PATH"]}
    def run(cmd): return sp.run(cmd,env=env,capture_output=True,text=True)
    def guest(file):
        r=run([sys.executable,"-c","import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).value())",file])
        if r.returncode:
            assert "libpkgdep.so" in r.stderr
            return "missing provider"
        return r.stdout.strip()
    results={}
    for name in ("aligned","missing","third","verdefnum"):
        src = d/name
        b = src.read_bytes()
        observed = common.base.observe(src)
        assert run([selected,"validate",src]).returncode==0
        direct = run([sdk/"lean","--run",HERE/"Inspect.lean",src])
        record = {"original":sha(b),"roles":observed,"direct":[direct.returncode,direct.stdout.strip(),direct.stderr]}
        for kind,cmd in [("normal",[sdk/"lean","--run",main]),("selected",[selected]),("upstream",[upstream])]:
            dest=d/(name+"-"+kind)
            dest.write_bytes(b"sentinel")
            r=run([*cmd,"--add-rpath","x","--output",dest,src])
            result={"exit":r.returncode,"stderr":r.stderr,"stdout":r.stdout,"sha":sha(dest.read_bytes())}
            if r.returncode:
                assert dest.read_bytes()==b"sentinel"
            else:
                assert run([selected,"validate",dest]).returncode==0
                result["roles"]=common.base.observe(dest)
                result["printedPath"]=run([selected,"--print-rpath",dest]).stdout.strip()
                result["guest"]=guest(dest)
            record[kind]=result
        assert src.read_bytes()==b
        results[name]=record
    assert results["aligned"]["normal"]["sha"]=="ebc47eeb670bf6e6fa0d5ad269f3aff4bfce1a278bb9021bbbb68db194f6e250"
    assert results["third"]["direct"][1]=="named ADD request differs",results["third"]
    assert results["verdefnum"]["direct"][1]=="local version definitions require a retained spelling reader"
    for n in ("missing","third","verdefnum"):
        assert results[n]["normal"]["exit"]==1 and results[n]["normal"]["stderr"]==results[n]["selected"]["stderr"]
    for k in ("named","linked","loaded"):
        old=results["aligned"]["roles"][k]; final=results["aligned"]["normal"]["roles"][k]
        assert final==[(tag,(val+":x") if tag=="RUNPATH" else val) for tag,val in old]
    moved=work/"moved"; d.rename(moved)
    assert guest(moved/"aligned-normal")=="37"
    (moved/"libpkgdep.so").rename(moved/"withdrawn")
    assert guest(moved/"aligned-normal")=="missing provider"
    return results | {"afterDirectoryMove":37,"afterWithdrawal":"missing provider"}

if __name__=="__main__":
    print(json.dumps(controls(*map(lambda p:Path(p).resolve(),sys.argv[1:])),indent=1))
