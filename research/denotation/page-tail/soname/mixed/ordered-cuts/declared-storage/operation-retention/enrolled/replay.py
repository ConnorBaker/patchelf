"""Run against a normal d111 compiler prefix and the archived native executable."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tarfile
import tempfile

sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
source=here.parent
ledger=source.parent/"normal-native-d11194a45/main.json.gz"
recipe=runpy.run_path(str(source/"add-witness/realize.py"))["realize"]
by_name=runpy.run_path(str(source/"symbol-address.py"))["make"]
probe="""import ctypes,json,sys
lib=ctypes.CDLL(sys.argv[1])
def get(name,t):
 try: return t.in_dll(lib,name).value
 except ValueError: return None
print(json.dumps([get('_start',ctypes.c_ubyte),get('sampled',ctypes.c_ubyte),get('package_observation',ctypes.c_int)]))
"""
sha=lambda b: hashlib.sha256(b).hexdigest()
checked=lambda *args,**opts: subprocess.check_output(args,**opts)

def run(w,sdk,lower,archive):
    records=json.loads(gzip.decompress(ledger.read_bytes()))
    assert sha((sdk/"lean").read_bytes())==records["sdk"]["lean"]
    mods=records["modules"]; names=set()
    def bind(n):
        if n in names:return
        names.add(n); r=mods[n]
        for ext,digest in {".lean":r["sourceSHA"],**r["facets"]}.items():
            f=lower/(n.replace(".","/")+ext)
            assert sha(f.read_bytes())==digest,f
        for m in r["direct"]:bind(m)
    bind("Patchelf.CLI.Flags")
    env=dict(os.environ,PATH=str(sdk)+":"+os.environ["PATH"],LEAN_PATH=str(w)+":"+str(lower))
    (w/"File.lean").write_bytes((here/"File.lean").read_bytes())
    for ext in ["File.lean","Probe.lean"]:
        f=(w/ext) if ext=="File.lean" else here/ext
        deps=checked(sdk/"lean","--deps",f,cwd=w,env=env,text=True).splitlines()
        assert [s for s in deps if Path(s).is_relative_to(lower)]==[str(lower/"Patchelf/CLI/Flags.olean")]
    checked(sdk/"lean","-DwarningAsError=true","-o","File.olean","File.lean",env=env,cwd=w)
    checked(sdk/"leanchecker","File",env=env,cwd=w)
    (w/"Axioms.lean").write_text("import File\n#print axioms TypedAdd.prepared\n#print axioms TypedAdd.atFile\n")
    axioms=checked(sdk/"lean","-DwarningAsError=true","Axioms.lean",env=env,cwd=w,text=True).splitlines()
    assert all("sorryAx" not in line and "native" not in line for line in axioms)
    native=w/"native"
    if archive.suffix==".zst":
        with native.open("wb") as out: subprocess.run(["zstd","-qdc",archive],stdout=out,check=True)
        native.chmod(0o700)
    else: native=archive
    assert sha(native.read_bytes())=="301d185fffaee3da2342a61c22d9dbd75d58fe49202905b8cafa1931538ae3b8"
    d=w/"bin";lib=w/"lib";d.mkdir();lib.mkdir()
    subprocess.run(["cc","-x","c","-shared","-fPIC","-","-o",lib/"long-directory-name"],input=b"int package_observation=917;",check=True)
    with tarfile.open(source.parents[2]/"fixtures.tar.gz") as a:
        b=bytearray(a.extractfile("base").read())
    assert sha(b)=="0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0"
    b[268]=17;struct.pack_into("<HQQ",b,270,8,0x400238,1);b[0x238]=0x85
    assert sha(b)=="dab19b83b36701c4605921f87c690b83a5f156a7732c39f99f3d8b58046b8a1f"
    src=d/"source";src.write_bytes(b);src.chmod(0o755)
    raw="$ORIGIN/../lib/long-directory-name"
    for name,op in [("added","--add-needed"),("path","--set-rpath")]:
        checked(native,op,raw,"--output",d/name,src)
    good=recipe(b,(d/"added").read_bytes(),(d/"path").read_bytes()); assert sha(good)=="abb5c56f9e0496502e3afe729377882516e8345fd3646e97476a5d0975ddeb49"
    (d/"owner").write_bytes(good); (d/"name").write_bytes(by_name(b,good))
    assert good[269]==0 and good.count(b"_start\0")==1 and struct.unpack_from("<I",good,0x168)[0]==0x39600020
    for name,at,change in [("renamed",good.index(b"_start\0")+5,b"k"),("hidden",269,b"\2"),("instruction",0x168,struct.pack("<I",0x52800000))]:
        q=bytearray(good);q[at:at+len(change)]=change;(d/name).write_bytes(q)
    cases=["source","added","owner","name","renamed","hidden","instruction"]
    lean=checked(sdk/"lean","-DwarningAsError=true","--run",here/"Probe.lean","bin/source",*["bin/"+k for k in cases],cwd=w,env=env,text=True).split("bin/")[1:]
    assert len(lean)==len(cases)
    result={}
    for n,msg in zip(cases,lean):
        f=d/n;f.chmod(0o755)
        libdl=json.loads(checked(sys.executable,"-IS","-c",probe,f))
        startup=subprocess.run([f]).returncode
        assert libdl=={"source":[133,0,None],"added":[0,0,917],"renamed":[None,0,917],"hidden":[None,0,917]}.get(n,[133,0,917])
        assert startup==(0 if n in ("added","instruction") else 53)
        assert ("combined(Except.ok ())" in msg)==(n!="added")
        assert ("fullRoleGoal=true" in msg)==(n not in ("source","renamed"))
        assert "ordinary=true" in msg and "valid=true" in msg
        result[n]={"output":sha(f.read_bytes()),"glibc":libdl,"linuxExit":startup,"strictLean":" ".join(msg.split())}
    return {"inputs":len(names),"inputPhysical":sum(mods[n]["physical"] for n in names),
            "clientPhysical":len((w/"File.lean").read_bytes().splitlines()),"clientInterfaceBytes":(w/"File.olean").stat().st_size,
            "axioms":axioms,"cases":result}

if __name__=="__main__":
    sdk,lower,native,out=map(lambda a:Path(a).resolve(),sys.argv[1:])
    with tempfile.TemporaryDirectory(prefix="patchelf-add-objects-") as folder:
        data=run(Path(folder),sdk,lower,native)
    out.write_text(json.dumps(data,sort_keys=True,indent=2)+"\n")
