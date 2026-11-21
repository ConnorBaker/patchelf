"""Run the normal source-qualified and literal commands on precisely the same package inputs."""
import gzip, hashlib, json, os, subprocess
from pathlib import Path
def compare(repo,sdk,work,editor):
 r="05cf04ba0226e3e972e7e702b6512adfafa3e715"
 loc="research/production-cli-parity/foreign-official-mips-pages/"
 root=loc+"residual-consumers/backing-insertion/source-geometry/field-image/public-realization/"
 names=root+"joined-meaning/dynamic-name-owners"
 def git(rev,path):return subprocess.check_output(["git","-C",repo,"show",rev+":"+path])
 def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
 def ensure(ok,msg):
  if not ok:raise RuntimeError(msg)
 native="08a46e0f7a43604c0512d64abea6147eb86c276bfc5144dc0acaca7da301df24"
 ensure(sha(editor)==native,"final native hash")
 cases=json.loads(git(r,names+"/proposal/public/outputs.json"))
 ds=[work/n for n in ["f400","aecca","67eb"]]; d=work/"controls";d.mkdir()
 def lean(stage,script,*args):
  return subprocess.run([sdk/"bin/lean","--run",script,*args],cwd=d,env=dict(os.environ,LEAN_PATH=str(stage),PATH=str(sdk/"bin")+":"+os.environ["PATH"]),capture_output=True,check=True)
 (d/"Fixtures.lean").write_bytes(git(r,root+"selected-meaning/Fixtures.lean"))
 (d/"PublicModeCases.lean").write_bytes(git(r,root+"selected-meaning/both-modes/PublicModeCases.lean"))
 b=gzip.decompress(git("8d7683ef2f9375d7602b9f435108fb4ffeab51ae","research/production-cli-parity/mips-runtime-debug/selected-name-rights/fixtures/occupied-needed.elf.gz"))
 ensure(b[2008]==1,"original occupied word")
 for n,v in [("free",0),("occupied",1)]:(d/(n+".elf")).write_bytes(b[:2008]+bytes([v])+b[2009:])
 (d/"provider.elf").write_bytes(gzip.decompress(git("471deccaf2e2c6344b50fc0fc80c771932776da5",loc+"version-filename-origin/libfoo.gz")))
 lean(ds[0],"Fixtures.lean","provider.elf")
 for file,tag in [("free.elf",0x6ffffefc),("provider.elf.prepared",0x7ffffffd)]:
  ns={"__name__":"variants"};exec(git(r,names+"/fixtures.py"),ns)
  for key,data in ns["variants"](d/file,tag):(d/(file+"."+key)).write_bytes(data)
 ns={"__name__":"same"};exec(git(r,names+"/proposal/same.py"),ns)
 for n,b in ns["make"]((d/"provider.elf.prepared.shared").read_bytes()):(d/n).write_bytes(b)
 records=[]
 for case in cases:
  n=case["name"];source=d/n; ensure(sha(source)==case["source"],(n,"fixture"))
  counted=b"$ORIGIN/libss" if n in ["same-index","other-index","provider.elf.prepared.shared","provider.elf.prepared.separate"] else b"/nonexistent:$ORIGIN/libs"
  (d/"request").write_bytes(counted)
  for stage in ds[1:]: lean(stage,"PublicModeCases.lean",n,"request",n+"."+stage.name+".")
  for mode in ["true","false"]:
   dst=d/(n+".native."+mode);flags=["--force-rpath"] if mode=="true" else []
   cmd=[*flags,"--set-rpath","@request","--output",dst.name,n]
   subprocess.run([editor,*cmd],cwd=d,check=True,capture_output=True)
   files=[d/(n+"."+stage.name+"."+mode) for stage in ds[1:]]+[dst]
   ensure(all(p.read_bytes()==dst.read_bytes() for p in files),(n,mode,"published bytes"))
   ensure(sha(dst)==case["results"][mode] and sha(source)==case["source"],(n,mode,"stored SHA"))
   records.append(dict(input=n,source=case["source"],request=counted.hex(),forced=mode,argv=cmd,output=sha(dst),size=dst.stat().st_size))
 (work/"outputs.json").write_text(json.dumps(dict(editor=native,cases=records),indent=2)+"\n")
 print("20 original inputs/modes: aecca and 67eb certified bytes = literal 67eb native; expected SHAs exact",flush=True)
