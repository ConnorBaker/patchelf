"""Recompile the changed-source reverse import cone on an established NativePublic parent."""
import argparse,concurrent.futures,hashlib,json,os,re,shutil,subprocess
from graphlib import TopologicalSorter
from pathlib import Path

ap=argparse.ArgumentParser(description=__doc__)
for name in ("sdk","parent","old-project","project","out"):
    ap.add_argument("--"+name,type=Path,required=True)
a=ap.parse_args()
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def imports(p):
    return set(re.findall(r"^\s*(?:(?:public|private|meta|all)\s+)*import\s+([\w.]+)",p.read_text(),re.M))
src=a.parent/"src"
out=a.out.resolve()
out.mkdir(parents=True,exist_ok=False)
table=json.loads((a.parent/"inputs.json").read_text())
parent=json.loads((a.parent/"build-record.json").read_text())
assert set(table)==set(parent)
deps={n:imports(src/(n+".lean")) for n in table}
for n in table:
    assert sha(src/(n+".lean"))==parent[n]["source"]
mods={}
changed=set()
for p in list((a.project/"Patchelf").rglob("*.lean"))+[a.project/"Patchelf.lean"]:
    rel=p.relative_to(a.project);n=".".join(rel.with_suffix("").parts);mods[n]=p;deps[n]=imports(p)
    if sha(p)!=sha(a.old_project/rel):changed.add(n)
assert changed=={"Patchelf.Elf.VersionDefinitions"}, changed
while True:
    new=changed|{n for n,imps in deps.items() if imps&changed}
    if new==changed:break
    changed=new
left=set(table)&changed
shared=set(table)-left
for n in shared:
    source=a.parent/"olean"/(n+".olean")
    assert sha(source)==parent[n]["olean"]
    for facet in source.parent.glob(n+".*"):
        shutil.copyfile(facet,out/facet.name)
lib=a.project/".lake/build/lib/lean"
cli=a.project/".lake/packages/Cli/.lake/build/lib/lean"
env={k:os.environ[k] for k in ("PATH","HOME")};env["LEAN_PATH"]=os.pathsep.join(map(str,(out,lib,cli)))
base=[str(a.sdk/"bin/lean"),"-DwarningAsError=true","-DmaxHeartbeats=200000","-j1"]
def bindings(n):
    files=subprocess.check_output([*base,"--deps",n+".lean"],cwd=src,env=env,text=True).splitlines()
    return {Path(p).name:sha(Path(p)) for p in files}
for n in shared:
    old={Path(p).name:v for p,v in parent[n]["deps"].items()}
    # Stronger than source agreement for the direct parents of any reused artifact.
    assert bindings(n)==old,(n,bindings(n),old)
def build(n):
    with (out/(n+".log")).open("w") as f:
        subprocess.run([*base,"-o",out/(n+".olean"),n+".lean"],cwd=src,env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
    return {"source":sha(src/(n+".lean")),"olean":sha(out/(n+".olean")),"bindings":bindings(n)}
graph=TopologicalSorter({n:deps[n]&left for n in left});graph.prepare()
rec={}
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    active={}
    while graph.is_active():
        active.update({pool.submit(build,n):n for n in graph.get_ready()})
        done,_=concurrent.futures.wait(active,return_when=concurrent.futures.FIRST_COMPLETED)
        for f in done:
            n=active.pop(f);rec[n]=f.result();graph.done(n)
(out/"report.json").write_text(json.dumps({"shared":sorted(shared),"built":rec},indent=2)+"\n")
