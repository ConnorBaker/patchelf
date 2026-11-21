"""Check the actual historical-domain wrappers in each environment and compare their reachable IR."""
import gzip,hashlib,json,os,runpy,subprocess,sys
from pathlib import Path
def bridge(repo,sdk,work):
 rev="05cf04ba0226e3e972e7e702b6512adfafa3e715"
 root="research/production-cli-parity/foreign-official-mips-pages/residual-consumers/backing-insertion/source-geometry/field-image/public-realization/joined-meaning/dynamic-name-owners/proposal/public/previous/"
 def git(p):return subprocess.check_output(["git","-C",repo,"show",rev+":"+root+p])
 def sig(p):return hashlib.sha256(p.read_bytes()).hexdigest()
 def ensure(ok,msg):
  if not ok:raise RuntimeError(msg)
 support=json.loads(git("extra-bindings.json"))
 tools=work/"bridge";tools.mkdir()
 for n in ["recover.py","LegacyBaseline.lean","PreviousExact.lean","PreviousTransfer.lean","IRProfile.lean","compare.py"]:(tools/n).write_bytes(git(n))
 b=work/"f400";subprocess.run([sys.executable,tools/"recover.py",b,b/"Previous.lean"],check=True)
 ensure(sig(b/"Previous.lean")=="64827fb795771f0d3e586159e4a63a303196fef653cb349a297b43ed0ad07418","recovered Previous source")
 ensure(__debug__,"IR comparison requires normal Python")
 records={}
 for name in ["f400","aecca","67eb"]:
  d=work/name;env=dict(os.environ,PATH=str(sdk/"bin")+":"+os.environ["PATH"],LEAN_PATH=str(d))
  def run(cmd,**kwargs):return subprocess.run(cmd,cwd=d,env=env,check=True,**kwargs)
  if name=="f400":
   (d/"HistoryNames.lean").write_bytes((tools/"LegacyBaseline.lean").read_bytes());ns=["HistoryNames","Previous","PreviousExact"]
  else:
   (d/"Previous.lean").write_bytes((b/"Previous.lean").read_bytes());ns=["Previous","PreviousTransfer"]
  (d/(ns[-1]+".lean")).write_bytes((tools/(ns[-1]+".lean")).read_bytes())
  if name=="67eb":
   text=subprocess.check_output(["git","-C",repo,"show","aecca572614736356793a17bed14c765ab435e5d:lean/Patchelf/Elf/ClassPathSlot.lean"]).decode()
   eq=text[text.index("def mipsGrowthVersions ("):text.index("/-- Change only",text.index("def mipsGrowthVersions ("))].strip()
   (d/"OriginalReducer.lean").write_text("import Patchelf.Elf.ClassPathSlot\nnamespace Patchelf.Elf.ClassView\n"+eq.replace("def mipsGrowthVersions","def originalGrowthVersions",1)+"\ntheorem reducer_exact : @mipsGrowthVersions = @originalGrowthVersions := rfl\nexample (tag : Nat) (rows : PathStrings) : setPathRefs (tag := tag) (name := none) rows = setPathRefs tag none rows := rfl\nend Patchelf.Elf.ClassView\n")
   ns.append("OriginalReducer")
  rows={}
  for n in ns:
   run(["lean","-DwarningAsError=true","-o",n+".olean",n+".lean"],capture_output=True)
   deps={}
   for line in run(["lean","--deps",n+".lean"],capture_output=True,text=True).stdout.splitlines():
    p=Path(line)
    if p.is_relative_to(sdk):continue
    deps[".".join(p.relative_to(d).with_suffix("").parts)]=sig(p)
   row=dict(source=sig(d/(n+".lean")),artifact=sig(d/(n+".olean")),direct=deps,physical=len((d/(n+".lean")).read_bytes().splitlines()));rows[n]=row
   if name!="67eb":ensure(row==support["dc020613b" if name=="f400" else "aecca572"]["leaves"][n],(n,row))
  for n in ([ns[-1]] if name!="67eb" else ["PreviousTransfer","OriginalReducer"]):run(["leanchecker",n])
  records[name]=rows
  subprocess.run([sdk/"bin/lean","-DwarningAsError=true","-s","131072",tools/"IRProfile.lean"],cwd=d,env=dict(env,IR_OUTPUT=str(d/"reachable.jsonl")),check=True)
 c=runpy.run_path(str(tools/"compare.py"))["compare"]
 result={}
 result["f400-aecca"]=c(work/"f400/reachable.jsonl",work/"aecca/reachable.jsonl")
 ensure(result["f400-aecca"]=={"functions":2286,"internalRenames":42},"old IR reachability")
 from ir_difference import difference
 comp=runpy.run_path(str(tools/"compare.py"))
 result["aecca-67eb"]=difference(comp["graph"],comp["ENTRY"],work/"aecca/reachable.jsonl",work/"67eb/reachable.jsonl")
 ensure(bool(result["aecca-67eb"]["changedDeclarations"]),"expected the recorded backend difference")
 (work/"bridge.json").write_text(json.dumps(dict(kernels=records,IR=result),indent=2)+"\n")
 print("IR comparison",result["f400-aecca"],"then",len(result["aecca-67eb"]["changedDeclarations"]),"different declarations",flush=True)
