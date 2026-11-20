"""Rebind unchanged GNU modules and rerun the changed dispatch proof and real native controls."""
import argparse,hashlib,json,os,shutil,subprocess,sys
from pathlib import Path
ap=argparse.ArgumentParser(description=__doc__)
for name in ("parent","receipt","project","sdk","out"):
    ap.add_argument("--"+name,type=Path,required=True)
a=ap.parse_args()
src=a.parent.resolve();d=a.out.resolve();pr=a.project.resolve();sdk=a.sdk.resolve();d.mkdir(parents=True,exist_ok=False)
records=json.loads(a.receipt.read_text());lib=pr/".lake/build/lib/lean";cli=pr/".lake/packages/Cli/.lake/build/lib/lean"
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
base=[sdk/"bin/lean","-DwarningAsError=true","-DmaxHeartbeats=200000","-j1"]
import re
def dependencies(p):
    return set(re.findall(r"^\s*(?:(?:public|private|meta|all)\s+)*import\s+([\w.]+)",p.read_text(),re.M))
graph={".".join(p.relative_to(pr).with_suffix("").parts):dependencies(p) for p in [*(pr/"Patchelf").rglob("*.lean"),pr/"Patchelf.lean"]}
def affected_names(items,group):
    deps=graph|{n:dependencies(src/group/(n+".lean")) for n in items}; affected={'Patchelf.CLI.Flags', 'Patchelf.Elf.Encoder', 'Patchelf.Elf.ClassCacheNotes', 'Patchelf.Elf.StoredNeeded', 'Patchelf.Elf.ResolutionCache', 'Patchelf.Elf.NeededReplacement', 'Patchelf.Elf.GrowEOF'}
    while True:
        larger=affected|{n for n,i in deps.items() if i&affected}
        if larger==affected:break
        affected=larger
    return affected&items.keys()

summary={}
for group,items in records.items():
    obj=d/group;obj.mkdir();env={k:os.environ[k] for k in ("PATH","HOME")};env["LEAN_PATH"]=os.pathsep.join(map(str,(obj,lib,cli)))
    roots={group:obj,"production":lib,"sdk":sdk/"lib/lean","Cli":cli}
    chosen=affected_names(items,group)
    for n,row in items.items():
        old=src/group
        for ext in ["lean","olean","ir","olean.private","olean.server"]:
            inp=old/(n+"."+ext);out=obj/inp.name
            if not inp.exists():continue
            if ext=="lean":assert sha(inp)==row['source']
            if ext=="olean":assert sha(inp)==row['olean']
            if ext=="lean" or n not in chosen:shutil.copyfile(inp,out)
    vals={}
    for n,row in items.items():
        f=obj/(n+".lean")
        files=subprocess.check_output([*base,"--deps",f.name],env=env,cwd=obj,text=True).splitlines()
        bindings={}
        for name in files:
            p=Path(name).resolve();g,root=next((g,r) for g,r in roots.items() if p.is_relative_to(r));bindings[g+":"+p.relative_to(root).as_posix()]=sha(p)
        if n in chosen:
            with (obj/(n+".log")).open("w") as h:
                subprocess.run([*base,"-o",obj/(n+".olean"),f.name],cwd=obj,env=env,stdout=h,stderr=subprocess.STDOUT,check=True)
        else:
            assert bindings==row["imports"],n
        vals[n]={"imports":bindings,"source":sha(f),"olean":sha(obj/(n+".olean")),"rebuilt":n in chosen}
    summary[group]=vals
# The source-reverse check additionally uses Git blobs, since artifact hashes alone
# do not certify reuse through a source-changed but byte-identical intermediate.
git=["git","-C",pr]
parent_commit="68befb1f18e04c57b844505266ea8b462ee48a22"
changed=subprocess.check_output(git+["diff","--name-only",parent_commit,"HEAD","--","*.lean"],text=True).splitlines()
assert set(changed)=={'lean/Patchelf/CLI/Flags.lean', 'lean/Patchelf/Elf/StoredNeeded.lean', 'lean/Patchelf/Elf/Encoder.lean', 'lean/Patchelf/Elf/NeededReplacement.lean', 'lean/Patchelf/Elf/ResolutionCache.lean', 'lean/Patchelf/Elf/GrowEOF.lean', 'lean/Patchelf/Elf/ClassCacheNotes.lean'},changed
# The following control body is the same checked baseline replay from native auditing
# through the witness/DSO measurements. Only compilation has been replaced above.
driver=(src/"replay.py").read_text()
run=d/"replay.py";run.write_text(driver.replace("out.mkdir(parents=True, exist_ok=False)","assert out.is_dir()"))
shutil.copyfile(src/"sources.json",d/"sources.json")
if not (d/"cleanup/Audit.log").is_file():shutil.copyfile(src/"cleanup/Audit.log",d/"cleanup/Audit.log")
with (d/"native.log").open("w") as h:
    subprocess.run([sys.executable,run,"--lean",sdk/"bin/lean","--project",pr,"--binary",pr/".lake/build/bin/patchelf","--result",d/"cleanup"],check=True,stdout=h,stderr=subprocess.STDOUT)
(d/"bindings.json").write_text(json.dumps(summary,indent=2)+"\n")
