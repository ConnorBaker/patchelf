"""Recompile the actual byte-indexed proof's source-reverse cone on a frozen joint product."""
import argparse,concurrent.futures,hashlib,json,os,re,shutil,subprocess
from graphlib import TopologicalSorter
from pathlib import Path

ap=argparse.ArgumentParser(description=__doc__)
for n in ("parent","original","project","research","sdk","out","receipt"):
    ap.add_argument("--"+n,type=Path,required=True)
ap.add_argument("--workers",type=int,default=3)
a=ap.parse_args(); old=a.original.resolve();new=a.project.resolve();oldproof=a.parent.resolve();out=a.out.resolve()
out.mkdir(parents=True,exist_ok=False)
src=out/"src";obj=out/"olean";logs=out/"logs"
for d in (src,obj,logs):d.mkdir()
pkg=a.research.resolve()/"research/production-cli-parity/path-insertion/validation"
published=json.loads((pkg/"byte-admission/receipt.json").read_text())
parent_source=json.loads(a.receipt.read_text())
parent={n:{"source":v["source"],"olean":v["olean"],"bindings":{f.split(":",1)[1]:h for f,h in v["bindings"].items()}} for n,v in parent_source["built"].items()}
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def imports(p):
    items=[]
    for line in p.read_text().splitlines():
        m=re.match(r"^\s*(?:(?:public|private|meta|all)\s+)*import\s+([^/\-]+)",line)
        if m:items.extend(m[1].split())
    return set(items)
def production(p):
    return {".".join(f.relative_to(p).with_suffix("").parts):f for f in [*(p/"Patchelf").rglob("*.lean"),p/"Patchelf.lean"]}
prior,now=production(old),production(new)
changed={n for n in prior.keys()|now.keys() if n not in prior or n not in now or sha(prior[n])!=sha(now[n])}
dependencies={n:imports(f) for n,f in now.items()}
for n,v in parent.items():
    f=oldproof/"src"/(n+".lean"); assert sha(f)==v["source"] and sha(oldproof/"olean"/(n+".olean"))==v["olean"]

    source=f.read_text()
    if "def viewTables " not in prior["Patchelf.Elf.ClassView"].read_text() and "def viewTables " in now["Patchelf.Elf.ClassView"].read_text() and n in ("PoolRead","StagedView"):
        ans=source.replace("  unfold View.backing\n","  unfold View.backing View.backingWith\n").replace("  unfold view\n","  unfold view viewTables\n")
        assert ans!=source
        source=ans;changed.add(n)
    if n=="Insertion":
        assert "FlagArgs.pathValue, FlagArgs.has," in source
        source=source.replace("FlagArgs.pathValue, FlagArgs.has,", "FlagArgs.pathValue, FlagArgs.has, replaceForeignNeeded,")
        changed.add(n)
    if n in ("PoolRead","StagedView") and "  unfold view viewTables\n" in source:
        source=source.replace("  unfold view viewTables\n","  unfold view viewTables identify\n")
        changed.add(n)
    dest=src/f.name;dest.write_text(source);dependencies[n]=imports(dest)
roots=sorted(changed)
while True:
    more=changed|{n for n,i in dependencies.items() if changed&i}
    if more==changed:break
    changed=more
shared=set(parent)-changed;affected=changed&set(parent)
sdk=a.sdk.resolve()
env={k:os.environ[k] for k in ("HOME","PATH")}
env["LEAN_PATH"]=os.pathsep.join(map(str,(obj,new/".lake/build/lib/lean",new/".lake/packages/Cli/.lake/build/lib/lean")))
exe=[str(sdk/"bin/lean"),"-DwarningAsError=true","-DmaxHeartbeats=200000","-j1"]
def actual(n):
    fs=subprocess.check_output([*exe,"--deps",n+".lean"],cwd=src,env=env,text=True).splitlines()
    return {str(Path(f).resolve()):sha(Path(f)) for f in fs}
def basenames(d):
    b={Path(f).name:h for f,h in d.items()}
    assert len(b)==len(d)
    return b
for file,h in published["extra_facets"].items():
    assert sha(oldproof/"olean"/file)==h
for n in shared:
    for f in (oldproof/"olean").glob(n+".*"):
        shutil.copyfile(f,obj/f.name)
for n in shared:
    assert basenames(actual(n))==basenames(parent[n]["bindings"]),n
rec={}
def build(n):
    log=logs/(n+".log");bindings=actual(n)
    with log.open("w") as f:
        subprocess.run([*exe,"-o",obj/(n+".olean"),n+".lean"],cwd=src,env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
    return {"source":sha(src/(n+".lean")),"olean":sha(obj/(n+".olean")),"bindings":bindings}
graph=TopologicalSorter({n:dependencies[n]&affected for n in affected});graph.prepare()
with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as pool:
    work={}
    while graph.is_active():
        for n in graph.get_ready():work[pool.submit(build,n)]=n
        done,_=concurrent.futures.wait(work,return_when=concurrent.futures.FIRST_COMPLETED)
        for f in done:
            n=work.pop(f);rec[n]=f.result();graph.done(n)
for n,v in rec.items():
    assert sha(obj/(n+".olean"))==v["olean"]
    for f,h in v["bindings"].items():assert sha(Path(f))==h
audit=out/"audit.log"
with audit.open("w") as f:
    audit_src=out/"AuditOwned.lean"
    audit_src.write_text("import CertifiedWitness\nimport Lean\nopen Lean Elab Command\n"+"".join(
        f'run_cmd do\n  let env ← getEnv\n  let some idx := env.getModuleIdx? `{n} | throwError "absent"\n'
        f'  for (decl, _) in env.constants.toList do\n    if env.getModuleIdxFor? decl == some idx then\n'
        f'      logInfo m!"OWN {n} {{decl}}"\n      elabCommand (← `(#print axioms $(mkIdent decl)))\n' for n in parent))
    subprocess.run([*exe,audit_src],env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
txt=audit.read_text()
owned=len(re.findall(r"^OWN ",txt,re.M))
axioms=sorted(set(n.strip() for g in re.findall(r"depends on axioms: \[(.*?)\]",txt) for n in g.split(",")))
assert owned>=1900 and set(axioms)<={"propext","Quot.sound","Classical.choice"}
subprocess.run(["python3",pkg/"byte-admission-review/replay.py","--lean",sdk/"bin/lean","--imports",obj,"--production",new,"--binary",new/".lake/build/bin/patchelf","--true","/usr/bin/true","--apt","/usr/bin/apt","--out",out/"controls"],check=True)
record={"product_commit":subprocess.check_output(["git","-C",new,"rev-parse","HEAD"],text=True).strip(),"binary_sha256":sha(new/".lake/build/bin/patchelf"),"seeds":roots,"shared":sorted(shared),"built":rec,"decls":owned,"axioms":axioms}
(out/"result.json").write_text(json.dumps(record,indent=2)+"\n")
