"""Bind the enclosing Main cone on top of the freshly built public proof closure."""
import concurrent.futures as F, gzip, hashlib, json, os, subprocess
from pathlib import Path
def literal(repo,sdk,work):
 final="67ebc86f31a8fe78895b09354db19e3339d66e39"
 root="research/production-cli-parity/mips-runtime-debug/ordered-path-action/polymorphic/"
 vendor="research/production-cli-parity/foreign-official-mips-pages/same-spelling-mode/normal-public/vendor/"
 def git(c,p):return subprocess.check_output(["git","-C",repo,"show",c+":"+p])
 def H(b):return hashlib.sha256(b).hexdigest()
 def require(ok,msg):
  if not ok:raise ValueError(msg)
 old=json.loads(gzip.decompress(git("e34089fdf26e6ca990bf79cc41f48c84f5139da9",root+"selected.json.gz")))
 pure=json.loads(gzip.decompress((work/"67eb.json.gz").read_bytes()))
 d=work/"67eb";env=dict(os.environ,PATH=str(sdk/"bin")+":"+os.environ["PATH"],LEAN_PATH=str(d))
 (work/"version").write_bytes(git(final,"version"))
 done={};fresh=set()
 def one(n):
  rel=Path(n.replace(".","/"));f=rel.with_suffix(".lean");b=rel.with_suffix(".olean")
  bs=gzip.decompress(git("b17aacb0aaefce430c5c4c082c93885879ce5910",vendor+n+".lean.gz")) if n.startswith("Cli.") else git(final,"lean/"+str(f))
  require(H(bs)==old[n]["source"],(n,"expected product source"))
  if n in pure:
   require((d/f).read_bytes()==bs and H((d/b).read_bytes())==pure[n]["artifact"],(n,"joint binding"))
  else:
   (d/f).parent.mkdir(parents=True,exist_ok=True);(d/f).write_bytes(bs)
   with open(d/(n+".literal.log"),"wb") as o:subprocess.run(["lean","-DwarningAsError=true","-o",b,f],cwd=d,env=env,check=True,stdout=o,stderr=o)
   fresh.add(n)
  deps={}
  for x in subprocess.check_output(["lean","--deps",f],cwd=d,env=env,text=True).splitlines():
   p=Path(x)
   if p.is_relative_to(sdk):continue
   deps[".".join(p.relative_to(d).with_suffix("").parts)]=H(p.read_bytes())
  require(deps=={k:done[k]["artifact"] for k in old[n]["imports"]},(n,"actual direct imports"))
  return n,dict(source=H(bs),artifact=H((d/b).read_bytes()),direct=deps,physical=len(bs.splitlines()),nonblank=sum(bool(x.strip()) for x in bs.splitlines()))
 with F.ThreadPoolExecutor(max_workers=3) as ex:
  while len(done)<len(old):
   batch=[n for n in old if n not in done and set(old[n]["imports"])<=done.keys()];require(batch,"cycle");done.update(ex.map(one,batch))
 require(all(pure[n]==r for n,r in done.items() if n in pure),"joint views")
 (work/"main.json.gz").write_bytes(gzip.compress(json.dumps(done,sort_keys=True).encode(),mtime=0))
 subprocess.run(["leanchecker","Patchelf.Main"],cwd=d,env=env,check=True)
 cone=set()
 def visit(n):
  if n in cone:return
  cone.add(n)
  for k in pure[n]["direct"]:visit(k)
 visit("PublicFile");union=done|{n:pure[n] for n in cone}
 (work/"union.json.gz").write_bytes(gzip.compress(json.dumps(union,sort_keys=True).encode(),mtime=0))
 print("Main",len(done),len(fresh),"fresh; corrected union",len(union),"modules",sum(len(v["direct"]) for v in union.values()),"edges",flush=True)
