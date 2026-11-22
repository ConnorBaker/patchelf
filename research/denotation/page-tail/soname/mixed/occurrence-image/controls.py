"""Selected and proposed ordinary commands, one fresh destination per edit."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
MIX = runpy.run_path(str(HERE.parent / "replay.py"))
API = runpy.run_path(str(MIX["PROBE"]))
KEY = "0123456789abcdfghijklmnpqrsvwxyz-old"
def digest(b):
    return hashlib.sha256(b).hexdigest()

def run(editors, validator, suite, scanner, lean, lower, trial):
    with tempfile.TemporaryDirectory() as tmp:
        w = Path(tmp)
        with tarfile.open(HERE.parent/"fixtures.tar.gz") as arc:
            arc.extractall(w, filter="data")
        for key,h in json.loads((HERE.parent/"fixtures.json").read_text()).items():
            assert digest((w/key).read_bytes()) == h
        gen = runpy.run_path(str(suite/"grow.py"))
        def observe(f):
            data = f.read_bytes()
            result = dict(sha=digest(data), size=len(data), linked=MIX["linked_roles"](data),
                          mapped=API["inspect"](f)[1],cache=MIX["cache_note"](data))
            if scanner:
                result["oldRef"] = subprocess.check_output([scanner,f,KEY]).decode().splitlines()
            if any(tag==1 for tag,_,_ in result["mapped"]):
                result["open"] = json.loads(subprocess.check_output([sys.executable,"-IS",MIX["PROBE"],"--probe",f],
                                          env={**os.environ,"LD_LIBRARY_PATH":str(w/"deps")}))
            else:
                result["execAndShared"] = gen["observe"](f)
            return result
        def store(name,live):
            data,_ = gen["build"](w,gen["STORE_PATH"],"libsample.so")
            f=w/name;f.write_bytes(data)
            rows,_,pool=API["inspect"](f); lo=rows[0][2];hi=rows[-1][2]+16
            b=bytearray(data);assert b[hi:hi+32]==bytes(32)
            b[lo+16:hi+16]=b[lo:hi]
            struct.pack_into("<QQ",b,lo,14,pool.index((gen["STORE_PATH"] if live else "sampled").encode()+b"\0"))
            f.write_bytes(b);f.chmod(0o755)
        store("dead",False);store("live",True)
        original=w/"duplicate";rows,_,pool=API["inspect"](original)
        def change(name, edits):
            b=bytearray(original.read_bytes())
            for pos,n in edits: struct.pack_into("<Q",b,pos,n)
            f=w/name;f.write_bytes(b);f.chmod(0o755)
        fr=next(p for t,i,p in rows if t==14)
        change("other-first", [(fr+8,pool.index(b"_start\0"))])
        change("bad-earlier", [(fr+8,0xffff)])
        change("no-path",[(p,24) for t,i,p in rows if t==15])
        change("no-soname",[(p,24) for t,i,p in rows if t==14])
        b=original.read_bytes(); sh=struct.unpack_from("<Q",b,40)[0]; stride,n=struct.unpack_from("<HH",b,58)
        dyn=next(sh+i*stride for i in range(n) if struct.unpack_from("<I",b,sh+i*stride+4)[0]==6)
        pi=struct.unpack_from("<I",b,dyn+40)[0]
        change("zero-pool",[(p+8,0) for t,i,p in rows if t==10]+[(sh+pi*stride+32,0)])
        labels=[("dup","duplicate",MIX["NEW"],MIX["PATH"],True),
                ("earlier","other-first",MIX["NEW"],MIX["PATH"],True),
                ("normal","needed-alias","freshalias",MIX["PATH"],False),
                ("reversed","needed-alias","freshalias",MIX["PATH"],False),
                ("forced","needed-alias","freshalias",MIX["PATH"],True),
                ("stored","duplicate",MIX["NEW"],"sampled",False),
                ("empty-request","duplicate",MIX["NEW"],"",True),
                ("absent-path","no-path",MIX["NEW"],MIX["PATH"],True),
                ("absent-soname","no-soname",MIX["NEW"],MIX["PATH"],True),
                ("earlier-bad","bad-earlier",MIX["NEW"],MIX["PATH"],True),
                ("empty-pool","zero-pool",MIX["NEW"],MIX["PATH"],True),
                ("dead","dead",MIX["NEW"],MIX["PATH"]*2,True), ("live","live",MIX["NEW"],MIX["PATH"]*2,True)]
        result={"original":{k:observe(w/k) for k in ("duplicate","other-first","needed-alias","dead","live")},"commands":[]}
        for profile,editor in editors.items():
            for case,source,name,path,force in labels:
                f=w/source;out=w/"out";before=f.read_bytes();out.write_bytes(b"unchanged");out.chmod(0o751)
                a=["--set-soname",name];p=["--set-rpath",path]; argv=(["--force-rpath"] if force else [])+(p+a if case=="reversed" else a+p)
                r=subprocess.run([editor,*argv,"--output",out,f],capture_output=True)
                assert f.read_bytes()==before
                row=dict(editor=profile,case=case,rc=r.returncode,stderr=r.stderr.decode(errors="replace").replace(str(w),"$W"))
                if r.returncode==0 and case not in ["earlier-bad","empty-pool"]:
                    valid=subprocess.run([validator,"validate",out],capture_output=True)
                    row["valid"]=valid.returncode;row["out"]=observe(out)
                elif r.returncode: row["sentinel"]=out.read_bytes()==b"unchanged"
                result["commands"].append(row);out.unlink()
        for mode,lib in [("selected",lower),("trial",trial)]:
            f=w/"duplicate";out=w/"out";raw=w/"raw"
            for count in [b"visible\x00more",b"\x00tail",b""]:
                raw.write_bytes(count);out.write_bytes(b"unchanged");out.chmod(0o751)
                r=subprocess.run([lean,"--run",HERE/"Counted.lean",f,out,MIX["NEW"],raw],
                                 env={**os.environ,"LEAN_PATH":str(lib)},capture_output=True)
                row=dict(editor=mode,raw=count.hex(),rc=r.returncode,stderr=r.stderr.decode().replace(str(w),"$W"))
                if r.returncode: row["sentinel"]=out.read_bytes()==b"unchanged"
                else:
                    row["out"]=observe(out)
                    _,entries,sp=API["inspect"](out)
                    _,i,_=next(v for v in entries if v[0] in (15,29))
                    row["counted"]=sp[i:i+len(count)+1]==count+b"\0"
                result["commands"].append(row);out.unlink()
        records={(r["editor"],r["case"]):r for r in result["commands"] if "case" in r}
        for case,_,_,_,_ in labels:
            old,new=records["selected",case],records["trial",case]
            if old["rc"]==0:
                assert new["out"]==old["out"]
            if case in {"absent-path","earlier-bad","empty-pool"}:
                assert (old["stderr"],old["sentinel"])==(new["stderr"],True) and new["sentinel"]
                continue
            assert new["rc"]==0 and new["valid"]==0
            other=records["upstream",case]["out"]
            assert new["out"]["linked"]==other["linked"]
            assert [(t,v) for t,_,v in new["out"]["mapped"]]==[(t,v) for t,_,v in other["mapped"]]
            if case in {"normal","forced","reversed"}:
                assert new["out"]["open"]==other["open"] and other["open"]["call"]==42
            else:
                assert new["out"]["execAndShared"]==[53,0]
            if scanner and case in {"dead","live"}:
                assert new["out"]["oldRef"]==other["oldRef"]==([KEY] if case=="live" else [])
        return result

if __name__=="__main__":
    p=argparse.ArgumentParser()
    for k in ("selected","candidate","upstream","fixture","lean","lower","trial"):
        p.add_argument("--"+k,type=Path,required=True)
    p.add_argument("--scanner",type=Path);a=p.parse_args()
    print(json.dumps(run(dict(selected=a.selected,trial=a.candidate,upstream=a.upstream),a.selected,
                         a.fixture,a.scanner,a.lean,a.lower,a.trial),indent=2))
