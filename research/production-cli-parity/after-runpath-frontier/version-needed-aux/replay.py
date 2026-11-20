"""Compare the source-qualified public command with independent header, string and version records."""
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
for k in ("lean","imports","fixture","out"):p.add_argument("--"+k,type=Path,required=True)
p.add_argument("--installed",type=Path,nargs="*",default=[])
args=p.parse_args()
root=Path(__file__).resolve().parent
fixture=args.fixture.resolve()
args.out.mkdir(parents=True,exist_ok=True)
work=Path(tempfile.mkdtemp(prefix="version owners ",dir=args.out.resolve()))
env={k:v for k,v in os.environ.items() if k in ("PATH","HOME","TMPDIR","LANG","LC_ALL")}
env["LEAN_PATH"]=str(args.imports.resolve())
tool=[str(args.lean.resolve()),"-DwarningAsError=true","-DmaxHeartbeats=200000","--run",str(root/"NeededUsefulMain.lean")]
def cli(*args):
    return subprocess.run([*tool,*map(str,args)],cwd=work,env=env,capture_output=True,text=True)
sha=lambda bs:hashlib.sha256(bs).hexdigest()
body=(root.parent/"needed-substitution"/"replay.py").read_bytes()
assert sha(body)=="b61fba090d8180793e1004d2d59abb92d2dcf0e123e40e93a4762f75b8d294f6"
ns={"struct":struct}; nodes=[v for v in ast.parse(body).body if isinstance(v,ast.FunctionDef) and v.name in ("u16","u64","inspect")]
exec(compile(ast.Module(nodes,[]),"baseline-elf-inspector","exec"),ns)
def oracle(raw):
    record,rows,sections,_=ns["inspect"](raw)
    dsec,=[s for s in sections if s[1]==6]
    ps=sections[dsec[6]]
    table=raw[ps[4]:ps[4]+ps[5]]
    def at(i):
        j=table.find(b"\0",i)
        assert j>=i
        return list(table[i:j])
    ds=[(False,list(n.encode()),at(v)) for n,v in zip(record["needed"],[v for t,v,p in rows if t==1],strict=True)]
    groups=[]
    for r,s in zip(record["runtime"],record["section"],strict=True):
        ds.append((True,list(r["filename"].encode()),list(s["filename"].encode())))
        assert r["revision"]==s["revision"]
        aux=[]
        for (rn,h,f,o),(sn,h2,f2,o2) in zip(r["aux"],s["aux"],strict=True):
            assert (h,f,o)==(h2,f2,o2)
            aux.append((h,f,o,list(rn.encode()),list(sn.encode())))
        groups.append((r["revision"],aux))
    return ds,groups
def read(path):
    res=cli("read",path)
    assert res.returncode==0,(path,res.stderr)
    actual=ast.literal_eval(res.stdout.replace("true","True").replace("false","False"))
    assert actual==oracle(path.read_bytes()),path
    return actual
def native(file,world):
    file.chmod(0o755)
    res=subprocess.run([file],env=env|{"LD_LIBRARY_PATH":str(fixture/world),"LD_BIND_NOW":"1"},capture_output=True,text=True)
    assert res.returncode==0,(file,world,res.stderr)
def change(label,source,request,diagnostic=None,expect_hash=None,world=None,readable=True):
    out=work/(label+"-out");out.write_bytes(b"destination-sentinel")
    srcsha=sha(source.read_bytes())
    before=read(source) if readable else None
    res=cli("set",source,out,*request)
    row=dict(case=label,source_sha256=srcsha,request=request)
    if diagnostic:
        assert res.returncode!=0 and diagnostic in res.stderr and out.read_bytes()==b"destination-sentinel",(label,res.stderr)
        row["refusal"]=res.stderr.strip()
    else:
        assert res.returncode==0,(label,res.stderr)
        after=read(out);assert before[1]==after[1],label
        mapping={x.encode():y.encode() for x,y in zip(request[::2],request[1::2])}
        assert after[0]==[(role,list(mapping.get(bytes(r),bytes(r))),list(mapping.get(bytes(s),bytes(s)))) for role,r,s in before[0]]
        row.update(output_sha256=sha(out.read_bytes()),ordered_requirements=before[1])
        if expect_hash:assert row["output_sha256"]==expect_hash
        if world:native(out,world);row["native_world"]=world
    assert sha(source.read_bytes())==srcsha
    return row
results=[]; info=json.loads((fixture/"receipt.json").read_text())
inputs={"duplicate-occurrence":"repeated-needed","unknown":"opaque-tag","split-suffix":"split-consumer","split-different":"divergent-consumer","zero-count":"zero-count-consumer"}
for case in (r for r in info["cases"] if r["implementation"]=="stored"):
    k=case["case"];f=fixture/inputs.get(k,"original-consumer")
    assert sha(f.read_bytes())==case["source_sha256"]
    opts=[v for p in case["request"] for v in p]
    results.append(change(k,f,opts,case.get("refused"),case.get("output_sha256"),
        "exchanged" if k in ("swap","repeat-key") else "suffix" if k.startswith("split") else None,readable=k!="zero-count"))
original=(fixture/"original-consumer").read_bytes()
_,_,secs,_=ns["inspect"](original);v,=[s for s in secs if s[1]==0x6ffffffe]
swap=["libalpha.so","libbeta.so","libbeta.so","libalpha.so"]
suffix=["libalpha.so","alpha.so"]
for label,offset,value,typ in [("count-zero",2,0,"H"),("aux-header-overlap",8,4,"I"),("terminating-overlap",8,4,"I")]:
    bs=bytearray(original);struct.pack_into("<"+typ,bs,v[4]+offset,value)
    if label=="terminating-overlap":
        # Auxiliary record starts at header+4; its vna_next is at header+16, and hash aliases vn_file.
        struct.pack_into("<I",bs,v[4]+16,0)
    f=work/label;f.write_bytes(bs)
    if label=="count-zero":native(f,"original")
    if label=="terminating-overlap":
        results.append(change("overlap-no-change",f,[],expect_hash=sha(bs)))
    msg={"count-zero":"invalid version auxiliary descriptor","aux-header-overlap":"auxiliary count or link differs",
         "terminating-overlap":"conflicting byte assignments or protected source reads"}[label]
    results.append(change(label,f,suffix,msg,readable=label=="terminating-overlap"))
raw=bytearray((fixture/"split-consumer").read_bytes());_,_,secs,_=ns["inspect"](raw)
vs,=[s for s in secs if s[1]==0x6ffffffe];pool=secs[vs[6]];start,n=pool[4:6]
assert raw[start:start+n].count(b"V_alpha")==1
raw[start:start+n]=raw[start:start+n].replace(b"V_alpha",b"L_alpha")
f=work/"two-auxiliary-names";f.write_bytes(raw);native(f,"original")
results.append(change("distinct-auxiliary-names",f,suffix,world="suffix"))
# Production emits different capacities, yet both domains contain 28 active rows and the same terminating slot.
prod=fixture/"swap-production";native(prod,"exchanged")
results.append(change("production-output-reentry",prod,swap,world="original"))
for f in args.installed:
    f=f.resolve()
    digest=sha(f.read_bytes())
    profile=json.loads((root.parent/"sparse-stored-needed"/"public-profile.json").read_text())
    record,=[r for r in profile if r["sha256"]==digest]
    results.append(change("installed-"+f.name,f,record["swap"],expect_hash=record["identical_output_sha256"]))
report=work/"auxiliary-controls.json";report.write_text(json.dumps(results,indent=2)+"\n");print(report)
