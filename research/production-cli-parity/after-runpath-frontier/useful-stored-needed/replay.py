"""Run the independently inspected existing NEEDED fixtures through the source-qualified command."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile
import time

p = argparse.ArgumentParser(description=__doc__)
for k in ("lean","imports","fixture","out"):
    p.add_argument("--"+k,type=Path,required=True)
a=p.parse_args()
root=Path(__file__).resolve().parent
fixture=a.fixture.resolve()
receipt=json.loads((fixture/"receipt.json").read_text())
oracle=root.parent/"needed-substitution"/"replay.py"
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(oracle.read_bytes())=="b61fba090d8180793e1004d2d59abb92d2dcf0e123e40e93a4762f75b8d294f6"
# Import only the inspector, since the pinned fixture generator runs its CLI at module scope.
nodes=[n for n in ast.parse(oracle.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in ("u16","u64","inspect")]
ns={"struct":struct}
exec(compile(ast.Module(nodes,[]),str(oracle),"exec"),ns)
inspect=lambda file:ns["inspect"](file.read_bytes())[0]
a.out.mkdir(parents=True,exist_ok=True)
work=Path(tempfile.mkdtemp(dir=a.out.resolve(),prefix="source eligible "))
env={k:v for k,v in os.environ.items() if k in ("PATH","HOME","TMPDIR","LANG","LC_ALL")}
env["LEAN_PATH"]=str(a.imports.resolve())
sdk=[str(a.lean.resolve()),"-DwarningAsError=true","-DmaxHeartbeats=200000","--run",str(root/"NeededUsefulMain.lean")]
def cli(*args):
    t=time.monotonic()
    r=subprocess.run([*sdk,*args],cwd=work,env=env,capture_output=True,text=True)
    return r,round(time.monotonic()-t,4)

def ordered(o):
    assert all(x is not None for x in o["needed"])
    to_bytes=lambda s:list(s.encode())
    # All fixtures bind SHT_DYNAMIC to the same pool as runtime DT_NEEDED.
    return [[False,to_bytes(n),to_bytes(n)] for n in o["needed"]]+[
        [True,to_bytes(r["filename"]),to_bytes(s["filename"])] for r,s in zip(o["runtime"],o["section"],strict=True)]

def read(file,expected):
    r,elapsed=cli("read",file)
    assert r.returncode==0,(file,r.stderr)
    result=json.loads(json.dumps(ast.literal_eval(r.stdout.strip().replace("true","True").replace("false","False"))))
    assert result==ordered(expected),(file,result,ordered(expected))
    return elapsed

def native(file,world,baseline):
    r=subprocess.run([file],cwd=work,env=env|{"LD_LIBRARY_PATH":str(fixture/world),"LD_BIND_NOW":"1"},
                     capture_output=True,text=True)
    assert r.returncode==baseline["exit"],(file,world,r.stderr,baseline)
    if r.returncode:
        assert "V_alpha" in r.stderr and "V_beta" in r.stderr
    return {"world":world,"exit":r.returncode}

source_files={"duplicate-occurrence":"repeated-needed","unknown":"opaque-tag","split-suffix":"split-consumer",
              "split-different":"divergent-consumer","zero-count":"zero-count-consumer"}
rows=[]
for case in (c for c in receipt["cases"] if c["implementation"]=="stored"):
    label=case["case"]
    src=fixture/source_files.get(label,"original-consumer")
    source_hash=sha(src.read_bytes())
    assert source_hash==case["source_sha256"]
    out=work/label
    out.write_bytes(b"destination sentinel")
    src_observed=inspect(src)
    item=dict(case=label,input_sha256=source_hash,request=case["request"])
    if label!="zero-count":
        item["source_read_seconds"]=read(src,src_observed)
    result,item["set_seconds"]=cli("set",src,out,*(v for pair in case["request"] for v in pair))
    assert sha(src.read_bytes())==source_hash
    if "refused" in case:
        assert result.returncode and out.read_bytes()==b"destination sentinel",(label,result.stdout,result.stderr)
        item["refusal"]=result.stderr.strip()
        item["sentinel_unchanged"]=True
        if label=="zero-count":
            reader,_=cli("read",src)
            assert reader.returncode!=0 and reader.stderr.strip()==item["refusal"]
    else:
        assert result.returncode==0,(label,result.stderr)
        got=inspect(out)
        assert src_observed==case["source"] and got==case["emitted"],label
        assert sha(out.read_bytes())==case["output_sha256"]
        item.update(output_sha256=case["output_sha256"],target_read_seconds=read(out,got),
                    source_observation=ordered(src_observed),target_observation=ordered(got))
        out.chmod(0o755)
        item["native"]=[native(out,k.removesuffix("_world"),case[k]) for k in (
              "original_world","exchanged_world","suffix_world") if k in case]
    rows.append(item)
assert len(rows)==8
# A conservative-source-domain counterexample. The version-linked pool spans some
# irrelevant bytes in addition to all original referenced strings, including a
# changed DT_NEEDED value. Both the source and prior stored output remain readable.
alias=work/"oversized-linked-table"
raw=bytearray((fixture/"split-consumer").read_bytes())
_,dyn,sections,_=ns["inspect"](raw)
dsec,=[s for s in sections if s[1]==6]
vsec,=[s for s in sections if s[1]==0x6ffffffe]
original_pool=sections[dsec[6]]
first=next(pos for tag,val,pos in dyn if tag==1)
size=first+16-original_pool[4]
assert original_pool[5]<size and dsec[6]!=vsec[6]
header=ns["u64"](raw,40)+ns["u16"](raw,58)*vsec[6]
struct.pack_into("<QQ",raw,header+24,original_pool[4],size)
alias.write_bytes(raw);alias.chmod(0o755)
alias_before=inspect(alias)
assert native(alias,"original",{"exit":0})["exit"]==0
args=["libalpha.so","libbeta.so","libbeta.so","libalpha.so"]
prior=work/"checked-alias"
old=[*sdk[:-1],str(root.parent/"needed-substitution"/"StoredNeededMain.lean"),str(alias),str(prior),*args]
r=subprocess.run(old,cwd=work,env=env,capture_output=True,text=True)
assert r.returncode==0,r.stderr
prior.chmod(0o755)
alias_after=inspect(prior)
for col in ("runtime","section"):
    assert [v["filename"] for v in alias_after[col]]==[dict(zip(args[::2],args[1::2])).get(v["filename"],v["filename"]) for v in alias_before[col]]
read(alias,alias_before)
read(prior,alias_after)
assert native(prior,"exchanged",{"exit":0})["exit"]==0
refused=work/"qualified-alias";refused.write_bytes(b"sentinel")
r,elapsed=cli("set",alias,refused,*args)
assert r.returncode and "conflicting byte assignments or protected source reads" in r.stderr and refused.read_bytes()==b"sentinel"
ablation=dict(input_sha256=sha(raw),linked_pool_pos=original_pool[4],linked_pool_len=size,
              changed_needed_pos=first+8,prior_output_sha256=sha(prior.read_bytes()),
              source_observation=ordered(alias_before),prior_observation=ordered(alias_after),
              old_exchanged_provider_exit=0,new_refusal=r.stderr.strip(),new_seconds=elapsed,sentinel_unchanged=True)

report=dict(cases=rows,oversized_linked_pool=ablation,baseline_receipt_sha256=sha((fixture/"receipt.json").read_bytes()),
            native_provider_sha256={f"{w}/{f.name}":sha(f.read_bytes()) for w in ("original","exchanged","suffix") for f in sorted((fixture/w).glob("*.so"))})
(work/"successor-controls.json").write_text(json.dumps(report,indent=2)+"\n")
print(work/"successor-controls.json")
