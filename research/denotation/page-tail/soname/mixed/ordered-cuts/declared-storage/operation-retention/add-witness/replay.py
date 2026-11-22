"""Replay the source-bound ADD feasibility witness, and then move and withdraw its provider."""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import resource
import runpy
import struct
import subprocess
import sys
import tarfile
import tempfile

sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
previous=runpy.run_path(str(here.parent/"replay.py"))
layout=runpy.run_path(str(here/"realize.py"))
get=previous["widths"]["table"]
names=previous["reads"]
raw=previous["requested"]
def h(b):return hashlib.sha256(b).hexdigest()
def checked(*args):return subprocess.check_output(args).decode().strip()
def object_at(file):
    return checked(sys.executable,"-IS","-c",previous["probe"],file,"1").splitlines()

def run(native,upstream,w):
    pkg=w/"pkg";d=pkg/"bin";d.mkdir(parents=True);lib=pkg/"lib"/"long-directory-name";lib.parent.mkdir()
    subprocess.run(["cc","-shared","-fPIC","-nostdlib","-Wl,--build-id=none","-x","c","-","-o",lib],
                   input=b"int package_observation = 917;",check=True)
    with tarfile.open(previous["ROOT"].parents[1]/"fixtures.tar.gz") as arc:
        b=bytearray(arc.extractfile("base").read())
    assert h(b)=="0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0"
    b[268]=17;struct.pack_into("<HQQ",b,270,8,0x400238,1);b[0x238]=0x85
    orig=d/"source";orig.write_bytes(b);orig.chmod(0o755)
    def edit(editor,op,name):
        f=d/name;checked(editor,op,raw,"--output",f,orig);f.chmod(0o755);return f
    added=edit(native,"--add-needed","added");placed=edit(native,"--set-rpath","separated")
    cpp=edit(upstream,"--add-needed","upstream")
    out=d/"witness";out.write_bytes(layout["realize"](b,added.read_bytes(),placed.read_bytes()));out.chmod(0o755)
    assert h(out.read_bytes())=="abb5c56f9e0496502e3afe729377882516e8345fd3646e97476a5d0975ddeb49"
    def observed(f):
        buf=f.read_bytes();v=get(buf);ps,ss=layout["fields"](buf)
        return dict(sha=h(buf),bytes=len(buf),linkedAndRuntime=names(buf,v),rows=v["programRows"],symbol=v["symbol"],
                    dynamicSection=v["section"],dynamicProgram=v["program"],exec=subprocess.run([f]).returncode,
                    objects=object_at(f),valid=subprocess.run([native,"validate",f],capture_output=True).returncode,
                    publicPrint=[checked(native,"--print-"+k,f) for k in ("needed","soname","rpath")])
    results={f.name:observed(f) for f in (orig,added,cpp,out)}
    assert results["witness"]["linkedAndRuntime"]==results["added"]["linkedAndRuntime"]
    assert results["witness"]["publicPrint"]==[raw,"libsample.so","/original/long"]
    assert results["witness"]["valid"]==0
    assert [(r["exec"],r["objects"]) for r in results.values()]==[
        (53,["85","0","absent"]),(0,["00","0","917"]),(53,["5a","0","917"]),(53,["85","0","917"])]
    for name,f,displacement in [("watch-source",orig,"owned"),("watch-stale",out,"absolute"),("watch-rebased",out,"owned")]:
        copy=bytearray(f.read_bytes());_,s=layout["fields"](copy);sym=s[3][1];pool=s[sym[6]][1]
        ent=next(i for i in range(sym[4],sum(sym[4:6]),24) if copy.startswith(b"sampled\0",pool[4]+struct.unpack_from("<I",copy,i)[0]))
        _,got=s[7];struct.pack_into("<HQQ",copy,ent+6,7,(got[3] if displacement=="owned" else 0x400180)+8,1)
        watcher=d/name;watcher.write_bytes(copy);watcher.chmod(0o755)
        obj=object_at(watcher);fixed=checked(sys.executable,"-IS","-c",
            'import ctypes,sys;x=ctypes.CDLL(sys.argv[1]);s=ctypes.c_ubyte.in_dll(x,"_start");print(ctypes.c_ubyte.from_address(ctypes.addressof(s)-176).value)',watcher)
        results[name]=dict(sha=h(copy),objects=obj,originalGOTPLT8=fixed,exec=subprocess.run([watcher]).returncode,
            valid=subprocess.run([native,"validate",watcher],capture_output=True).returncode)
    assert [(results[n]["objects"][1],results[n]["originalGOTPLT8"]) for n in ("watch-source","watch-stale","watch-rebased")]==[("0","0"),("1","1"),("0","1")]
    moved=w/"elsewhere";pkg.rename(moved);out=moved/"bin"/"witness";lib=moved/"lib"/"long-directory-name"
    results["relocated"]=object_at(out);lib.rename(lib.with_name("withdrawn"))
    r=subprocess.run([sys.executable,"-IS","-c",previous["probe"],out,"1"],capture_output=True)
    assert results["relocated"]==["85","0","917"] and r.returncode!=0 and b"long-directory-name" in r.stderr
    results["withdrawn"]={"status":r.returncode,"lastLine":r.stderr.decode().splitlines()[-1].replace(str(w),"$WORK")}
    assert h((moved/"bin"/"source").read_bytes())==h(b)
    return results

if __name__=="__main__":
    native,upstream=map(lambda s:Path(s).resolve(),sys.argv[1:])
    assert h(native.read_bytes())==previous["tail"]["NATIVE"]["candidate"]
    assert h(upstream.read_bytes())==previous["upstream_sha"]
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    with tempfile.TemporaryDirectory(prefix="declared-add-witness-") as tmp:
        print(json.dumps(run(native,upstream,Path(tmp)),indent=2))
