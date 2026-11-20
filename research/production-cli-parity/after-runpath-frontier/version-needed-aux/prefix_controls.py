"""Exercise the reachable DYNAMIC prefix against separate real PT and SHT extents."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

p=argparse.ArgumentParser(description=__doc__)
for n in ("lean","old_imports","new_imports","fixture","out"):
    p.add_argument("--"+n.replace("_","-"),type=Path,required=True)
a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=True)
work=Path(tempfile.mkdtemp(prefix="prefix ",dir=a.out.resolve()))
fixture=a.fixture.resolve()
rec=json.loads((fixture/"receipt.json").read_text())
control=next(r for r in rec["cases"] if r["case"]=="swap" and r["implementation"]=="production")
sha=lambda b:hashlib.sha256(b).hexdigest()
old=fixture/"original-consumer";produced=fixture/"swap-production"
assert sha(old.read_bytes())==control["source_sha256"] and sha(produced.read_bytes())==control["output_sha256"]
driver=work/"PrefixRead.lean"
driver.write_text("""import NeededStructure
open Patchelf.Research.UsefulStoredNeeded
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected file")
  let v ← IO.ofExcept (observe (← IO.FS.readBinFile file))
  IO.println (repr (v.map fun (role,(r,s)) => (role,r.data.toList,s.data.toList)))
""")
env={k:v for k,v in os.environ.items() if k in ("PATH","HOME","TMPDIR","LANG","LC_ALL")}
def read(path,imp):
    r=subprocess.run([a.lean.resolve(),"-DwarningAsError=true","-DmaxHeartbeats=200000","--run",driver,path],
              cwd=work,env=env|{"LEAN_PATH":imp},capture_output=True,text=True)
    return r.returncode,r.stdout.strip(),r.stderr.strip()

def layout(raw):
    assert raw[:6]==b"\x7fELF\x02\x01"
    ph,sh=struct.unpack_from("<QQ",raw,32)
    ps,pn,ss,sn=struct.unpack_from("<4H",raw,54)
    pg,=[q for q in [ph+i*ps for i in range(pn)] if struct.unpack_from("<I",raw,q)[0]==2]
    sec,=[q for q in [sh+i*ss for i in range(sn)] if struct.unpack_from("<I",raw,q+4)[0]==6]
    pos=struct.unpack_from("<Q",raw,pg+8)[0];extent=struct.unpack_from("<Q",raw,pg+32)[0]
    end=next(i+16 for i in range(0,extent,16) if struct.unpack_from("<Q",raw,pos+i)[0]==0)
    return pg,sec,pos,extent,struct.unpack_from("<Q",raw,sec+32)[0],end

raw=bytearray(produced.read_bytes());pg,sh,pos,pt,sht,need=layout(raw)
assert pt!=sht and need<=min(pt,sht)
def altered(name,fields):
    new=raw.copy()
    for at,v in fields: struct.pack_into("<Q",new,at,v)
    file=work/name;file.write_bytes(new)
    return file

def competing(file,name):
    data=bytearray(file.read_bytes());_,sec,_,_,_,end=layout(data)
    begin=struct.unpack_from("<Q",data,40)[0];stride,count=struct.unpack_from("<HH",data,58)
    spare=next(q for q in (begin+i*stride for i in range(count))
               if struct.unpack_from("<I",data,q+4)[0]==1 and struct.unpack_from("<Q",data,q+8)[0]&2==0)
    data[spare:spare+stride]=data[sec:sec+stride]
    struct.pack_into("<Q",data,spare+32,end+16)
    dst=work/name;dst.write_bytes(data);return dst
cases=[("prior-exact",old,True,True),("produced-split",produced,False,True),
       ("extra-row",altered("slack",[(sh+32,need+16)]),False,True),
       ("prior-exact-plus-competitor",competing(old,"competitor-exact"),True,True),
       ("two-prefix-candidates",competing(produced,"competitor-split"),False,False),
       ("one-byte-short",altered("short",[(sh+32,need-1)]),False,False),
       ("wrong-file-origin",altered("origin",[(sh+24,pos+16)]),False,False),
       ("pt-missing-null",altered("pt",[(pg+32,need-16)]),False,False)]
inputs=[]
for label,path,old_admits,new_admits in cases:
    prior=read(path,str(a.old_imports.resolve()));current=read(path,str(a.new_imports.resolve()))
    assert (prior[0]==0)==old_admits and (current[0]==0)==new_admits,(label,prior,current)
    if current[0]==0:
        vals=ast.literal_eval(current[1].replace("true","True").replace("false","False"))
        fields=control["source"] if label.startswith("prior-exact") else control["emitted"]
        expected=[(False,n,n) for n in fields["needed"]]+[(True,r["filename"],s["filename"])
                   for r,s in zip(fields["runtime"],fields["section"],strict=True)]
        assert [(role,bytes(r).decode(),bytes(s).decode()) for role,r,s in vals]==expected
    if old_admits:
        assert prior[1]==current[1]
    inputs.append(dict(case=label,input_sha256=sha(path.read_bytes()),prior_code=prior[0],new_code=current[0],
                       prior_error=prior[2],new_error=current[2]))
run=subprocess.run([produced],cwd=work,env=env|{"LD_LIBRARY_PATH":str(fixture/"exchanged"),"LD_BIND_NOW":"1"})
assert run.returncode==0
out=work/"capacity-controls.json"
out.write_text(json.dumps(dict(production_output=control["output_sha256"],pt=pt,sht=sht,live_plus_null=need,
                              exchanged_native_exit=run.returncode,controls=inputs),indent=2)+"\n")
print(out)
