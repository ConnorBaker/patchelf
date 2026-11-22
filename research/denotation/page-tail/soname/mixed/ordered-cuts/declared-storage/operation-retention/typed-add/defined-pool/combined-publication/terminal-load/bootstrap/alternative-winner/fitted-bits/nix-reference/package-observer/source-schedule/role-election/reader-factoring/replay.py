"""Rebuild the actual reader and its retained public clients, and check the all-input migration."""
import argparse, gzip, hashlib, json, os, runpy, shutil, subprocess as sp, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE=Path(__file__).resolve().parent
P=HERE.parent
PARENT=runpy.run_path(str(P/"replay.py"))
OLD=PARENT["gz"](P/"bindings.json.gz")
LEDGER=PARENT["gz"](HERE/"bindings.json.gz")
REPO=PARENT["MAPPED"]["REPO"]
sha=lambda b:hashlib.sha256(b).hexdigest()
def cmd(sdk,cwd,search,*args,extra=None):
    p=sp.run(args,cwd=cwd,env=os.environ|{"PATH":str(sdk)+":"+os.environ["PATH"],"LEAN_PATH":str(search)}|(extra or {}),
             capture_output=True,text=True)
    if p.returncode:raise RuntimeError((args,p.stdout,p.stderr))
    return p
def git(path):
    return sp.check_output(["git","-C",REPO,"show","15113183:lean/"+path])
def product():
    old=git("Patchelf/Elf/PathSymbolNames.lean").decode()
    source=(HERE/"Candidate.lean").read_text()
    body=source.split("namespace Patchelf.Elf.ClassView\n",1)[1].removesuffix("end Patchelf.Elf.ClassView\n")
    body=body.replace("def factoredPathNameSourceFor ","def pathNameSourceFor ")
    return old[:old.index("def pathNameSourceFor ")]+body+"\n"+old[old.index("def pathNameSource :="):]

def migration(sdk,work,old):
    work.mkdir()
    for n,r in LEDGER["migrationModules"].items():
        assert sha((HERE/(n+".lean")).read_bytes())==r["source"]
        shutil.copyfile(HERE/(n+".lean"),work/(n+".lean"))
    search=os.pathsep.join(map(str,[work,old]))
    for n in ["Candidate","TrialCore","AllModes"]:
        cmd(sdk,work,search,sdk/"lean","-DwarningAsError=true","-DmaxHeartbeats=200000","-o",n+".olean",n+".lean")
        assert sha((work/(n+".olean")).read_bytes())==LEDGER["migrationModules"][n]["facets"][".olean"]
    cmd(sdk,work,search,sdk/"leanchecker","--fresh","AllModes")

def build(sdk,work,old):
    """Every historical facet is authenticated; only the new transitive reverse is re-elaborated."""
    work.mkdir()
    for n,r in OLD["modules"].items():
        for ext,h in r["facets"].items():
            f=old/(n.replace(".","/")+ext)
            assert sha(f.read_bytes())==h,(n,ext)
    modules=LEDGER["modules"]; rebuild=set(LEDGER["recompiled"])
    changed={n for n in modules if modules[n]["source"]!=OLD["modules"][n]["source"]}
    assert changed==set(LEDGER["sourceChanged"])
    reverse=changed.copy()
    while more:={n for n,r in modules.items() if set(r["direct"])&reverse}-reverse:reverse.update(more)
    assert reverse==rebuild
    assert set(OLD["modules"])-set(modules)==set(LEDGER["retired"])
    for n,r in modules.items():
        rel=n.replace(".","/");dst=work/(rel+".lean");dst.parent.mkdir(exist_ok=True,parents=True)
        if n not in rebuild:
            for ext,h in r["facets"].items():
                f=old/(rel+ext)
                assert sha(f.read_bytes())==h
                try:os.link(f.resolve(),work/(rel+ext))
                except OSError:shutil.copyfile(f,work/(rel+ext))
            if (old/(rel+".lean")).is_file():
                shutil.copyfile(old/(rel+".lean"),dst)
            continue
        src=old/(rel+".lean")
        raw=src.read_bytes() if src.exists() else git(rel+".lean")
        dst.write_bytes(raw)
        if n=="Patchelf.CLI.Flags" and sha(raw)!=OLD["modules"][n]["source"]:
            sp.run(["patch","-s","-p1","-i",P.parent/"flags.patch"],cwd=work,check=True)
        assert sha(dst.read_bytes())==OLD["modules"][n]["source"],n
        if n=="Patchelf.Elf.PathSymbolNames":dst.write_text(product())
    sp.run(["patch","-s","-p1","-i",HERE/"clients.patch"],cwd=work,check=True)
    (work.parent/"version").write_bytes(sp.check_output(["git","-C",REPO,"show","15113183:version"]))
    def one(n):
        rel=n.replace(".","/");src=work/(rel+".lean");r=modules[n]
        assert sha(src.read_bytes())==r["source"] and len(src.read_bytes().splitlines())==r["physical"],n
        deps=cmd(sdk,work,work,sdk/"lean","--deps",rel+".lean").stdout.splitlines()
        actual=sorted({'.'.join(Path(x).relative_to(work).with_suffix('').parts) for x in deps if Path(x).is_relative_to(work)})
        assert actual==r["direct"],(n,actual,r["direct"])
        cmd(sdk,work,work,sdk/"lean","-DwarningAsError=true","-DmaxHeartbeats=200000","-o",rel+".olean",rel+".lean")
        for ext,h in r["facets"].items():assert sha((work/(rel+ext)).read_bytes())==h,(n,ext)
    todo=rebuild.copy()
    with ThreadPoolExecutor(max_workers=2) as pool:
        while todo:
            ready=sorted(n for n in todo if not set(modules[n]["direct"])&todo)
            assert ready
            list(pool.map(one,ready));todo-=set(ready)
    return work

def controls(sdk,work,upper):
    work.mkdir()
    pkg=runpy.run_path(str(P.parent/"returned-file/replay.py")); pkg["cases"](work)
    sp.run(["python3",P.parents[2]/"make.py",work],cwd=REPO,check=True)
    files=[work/(k+".so") for k in ("separated","overlap","all32","last31")]
    registered=work/"registered";registered.mkdir()
    obs=cmd(sdk,upper,upper,sdk/"lean","-DwarningAsError=true",P/"CasesJoined.lean",extra={
      "ELF_QUALIFIED_OUTPUT":str(registered),"ELF_STORED_SOURCE_PATHS":"\n".join(map(str,files))}).stdout
    assert obs==(P/"cases.out").read_text()
    normal=work/"outputs";normal.mkdir()
    got=runpy.run_path(str(P/"ordinary.py"))["ordinary"](upper,sdk,work,normal)
    assert got==json.loads((P/"normal.json").read_text()),got
    for k,m in [('last31',191),('overlap',0),('separated',191)]:
        assert (registered/(k+".so")).read_bytes()==(normal/f"{k}-fallback-{m}").read_bytes()
    assert not (registered/"all32.so").exists()
    # Compare every fresh production result directly with the whole frozen 48-result trace.
    read=HERE/"controls"; exp=json.loads((read/"summary.json").read_text())
    names=runpy.run_path(str(read/"scenarios.py"))["make"](work,REPO,files[0])
    assert {n:sha((work/n).read_bytes()) for n in names}==exp["sources"]
    inspect=(read/"Controls.lean").read_text().replace("import Candidate","import Patchelf.Elf.PathSymbolNames")
    inspect="\n".join(line for line in inspect.splitlines() if "let after :=" not in line and "unless detail ==" not in line)+"\n"
    driver=work/"ProductionReads.lean";driver.write_text(inspect)
    p=cmd(sdk,work,upper,sdk/"lean","-DwarningAsError=true","--run",driver,*names)
    assert sha(p.stdout.encode())==exp["fullSHA256"] and len(p.stdout.encode())==exp["fullBytes"]
    assert p.stderr==(read/"outcomes.txt").read_text()

def verify(sdk,workspace,baseline,full,warm):
    assert sha((sdk/"lean").read_bytes())==LEDGER["sdk"]
    if full:old=baseline
    else:
        old,_,records=PARENT["prepare"](workspace/"previous",sdk,baseline,warm)
        assert records==OLD
    migration(sdk,workspace/"old-proof",old)
    upper=build(sdk,workspace/"new",old)
    cmd(sdk,upper,upper,sdk/"leanchecker","--fresh","Publication")
    audit=lambda *xs:cmd(sdk,upper,upper,*xs).stdout
    observed=PARENT["audit"](upper,audit,sdk,LEDGER)
    assert observed==(HERE/"axioms.txt").read_text()
    controls(sdk,workspace/"fixtures",upper)
    print("Passed all-mode kernel, matched public closure, 48 full readers, 9 public commands")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("sdk",type=Path);p.add_argument("base",type=Path)
    mode=p.add_mutually_exclusive_group()
    mode.add_argument("--parent",action="store_true",help="complete 19308de08 proof/source-artifact prefix")
    mode.add_argument("--warm",action="store_true",help="verified 4ccd parent product, otherwise use 15113183")
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="stored-reader-") as d:verify(a.sdk.resolve(),Path(d),a.base.resolve(),a.parent,a.warm)
