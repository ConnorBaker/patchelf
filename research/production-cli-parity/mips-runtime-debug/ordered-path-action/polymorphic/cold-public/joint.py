"""Compile source closures in order and compare their verified files with the selected native."""
import argparse, concurrent.futures as F, gzip, hashlib, io, json, os, subprocess, tarfile
from pathlib import Path
p=argparse.ArgumentParser()
for k in ("repo","sdk","work","editor"):p.add_argument("--"+k,type=Path,required=True)
p.add_argument("--expect",type=Path)
a=p.parse_args();repo,sdk,work,editor=(getattr(a,k).resolve() for k in ("repo","sdk","work","editor"))
rev="05cf04ba0226e3e972e7e702b6512adfafa3e715";selected="67ebc86f31a8fe78895b09354db19e3339d66e39"
pfx="research/production-cli-parity/foreign-official-mips-pages/residual-consumers/backing-insertion/source-geometry/field-image/public-realization/"
families=pfx+"selected-meaning/both-modes";proposal=pfx+"joined-meaning/dynamic-name-owners";up=proposal+"/proposal/public"
def git(c,p):return subprocess.check_output(["git","-C",repo,"show",c+":"+p])
def gz(c,p):return json.loads(gzip.decompress(git(c,p)))
def H(b):return hashlib.sha256(b).hexdigest()
def require(ok,msg):
 if not ok:raise ValueError(msg)
require(H(editor.read_bytes())=='08a46e0f7a43604c0512d64abea6147eb86c276bfc5144dc0acaca7da301df24','selected native SHA')
work.mkdir(parents=True,exist_ok=True)
require(not any(work.iterdir()),'work directory must be empty')
orig,new=gz(rev,families+"/bindings.json.gz"),gz(rev,up+"/bindings.json.gz");routes=gz(rev,up+"/routes.json.gz")
with tarfile.open(fileobj=io.BytesIO(git(rev,up+"/generated-sources.tar.gz"))) as t:generated={m.name:t.extractfile(m).read() for m in t if m.isfile()}
def data(n,h):
 r=routes[h];return git(*r) if isinstance(r,list) else generated[n+"-"+h[:9]+".lean"]
def run(d,cmd,**kwargs):
 return subprocess.run(cmd,cwd=d,env=dict(os.environ,PATH=str(sdk/"bin")+":"+os.environ["PATH"],LEAN_PATH=str(d)),check=True,**kwargs)
require("commit f72c35b3f637c8c6571d353742168ab66cc22c00" in subprocess.check_output([sdk/"bin/lean","--version"],text=True),"SDK")
def assemble(name,g,prior=None):
 d=work/name;d.mkdir();done={};rebuilt=set()
 def one(n):
  row=g[n];rel=Path(n.replace(".","/"));src=rel.with_suffix(".lean");out=rel.with_suffix(".olean")
  (d/src).parent.mkdir(parents=True,exist_ok=True)
  bs=git(selected,"lean/"+str(src)) if name=="67eb" and n in ["Patchelf.Elf.ClassPathSlot","Patchelf.Elf.ClassPlacement"] else data(n,row["source"])
  h=H(bs);(d/src).write_bytes(bs)
  if name!="67eb" or n not in ["Patchelf.Elf.ClassPathSlot","Patchelf.Elf.ClassPlacement"]:require(h==row["source"],(n,"source"))
  deps={k:done[k]["artifact"] for k in row["direct"]}
  got={}
  for s in run(d,["lean","--deps",src],capture_output=True,text=True).stdout.splitlines():
   f=Path(s)
   if f.is_relative_to(sdk):continue
   got[".".join(f.relative_to(d).with_suffix("").parts)]=H(f.read_bytes())
  require(got==deps,(n,"compiler deps",got,deps))
  if name!="67eb":require(deps==row["direct"],(n,"historical bindings"))
  if prior and n in prior[1] and h==prior[1][n]["source"] and deps==prior[1][n]["direct"] and rebuilt.isdisjoint(deps):
   for ext in [".olean",".ir",".olean.private",".olean.server"]:
    f=rel.with_suffix(ext)
    if (prior[0]/f).exists():os.link(prior[0]/f,d/f)
  else:
   with open(d/(n+".compile.log"),"wb") as log:run(d,["lean","-DwarningAsError=true","-o",out,src],stdout=log,stderr=log)
   rebuilt.add(n)
  artifact=H((d/out).read_bytes())
  if name!="67eb":require(artifact==row["artifact"],(n,"artifact",artifact,row["artifact"]))
  return n,dict(source=h,artifact=artifact,direct=got,physical=len(bs.splitlines()),nonblank=sum(bool(line.strip()) for line in bs.splitlines()))
 with F.ThreadPoolExecutor(max_workers=3) as ex:
  while len(done)<len(g):
   batch=[n for n in g if n not in done and set(g[n]["direct"])<=done.keys()];require(batch,"cycle");done.update(ex.map(one,batch))
 ledger=gzip.compress(json.dumps(done,sort_keys=True).encode(),mtime=0);(work/(name+".json.gz")).write_bytes(ledger)
 (work/(name+"-fresh.json")).write_text(json.dumps(sorted(rebuilt)))
 print(name,len(done),"fresh",len(rebuilt),"edges",sum(len(v["direct"]) for v in done.values()),flush=True)
 return d,done
base=assemble("f400",orig)
middle=assemble("aecca",new,base)
final=assemble("67eb",new,middle)
if a.expect:require(final[1]==json.loads(gzip.decompress(a.expect.read_bytes())),"final source/facet graph")
for stage in [base,middle,final]:
 run(stage[0],["leanchecker","PublicFile"])
print("three PublicFile kernels pass",flush=True)
from compare import compare
compare(repo,sdk,work,editor)
from bridge import bridge
bridge(repo,sdk,work)
from literal import literal
literal(repo,sdk,work)
from audit import audit
audit(repo,work)
from type_link import type_link
type_link(sdk,work)
