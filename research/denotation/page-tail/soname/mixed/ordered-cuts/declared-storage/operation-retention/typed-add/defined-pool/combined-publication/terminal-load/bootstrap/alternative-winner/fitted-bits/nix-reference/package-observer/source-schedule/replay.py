"""Verify a frozen 15113183 VM, rebuild its two affected clients and exercise a real package request."""
import argparse
import gzip
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
PACKAGE = HERE.parent
sys.path.insert(0, str(PACKAGE))
import overlap as package

def digest(b):
    return hashlib.sha256(b).hexdigest()

def graph(w, base, lean):
    root = next(p for p in HERE.parents if p.name == "bootstrap")
    table = json.load(gzip.open(root/"bindings.json.gz"))
    parent = json.load(gzip.open(PACKAGE.parents[1]/"ordinary-source/parent-vm.json.gz"))
    assert table["source"] == parent["source"] and digest(lean.read_bytes()) == table["sdk"]
    for name, facets in parent["facets"].items():
        for suffix, expected in facets.items():
            assert digest((base/(name.replace(".", "/")+suffix)).read_bytes()) == expected, (name,suffix)
    changed = {"Patchelf.CLI.Flags"}
    while True:
        found = {name for name,row in table["modules"].items() if set(row["direct"]) & changed}
        if not found-changed:
            break
        changed.update(found)
    assert changed == {"Patchelf.CLI.Flags", "Patchelf.Main"}
    src = w/"src"
    src.mkdir()
    for name, facets in parent["facets"].items():
        if name in changed:
            continue
        for ext in facets:
            rel=name.replace(".", "/")+ext
            target=src/rel
            target.parent.mkdir(parents=True,exist_ok=True)
            try:
                os.link((base/rel).resolve(),target)
            except OSError:
                shutil.copyfile(base/rel,target)
    def git(path):
        return sp.check_output(["git","-C",HERE,"show",table["source"]+":"+path])
    (w/"version").write_bytes(git("version"))
    for name in changed:
        rel = name.replace(".", "/")+".lean"
        text = git("lean/"+rel)
        assert digest(text) == table["modules"][name]["source"]
        dest = src/rel
        dest.parent.mkdir(exist_ok=True,parents=True)
        dest.write_bytes(text)
    sp.run(["patch","-s","-p1","-i",HERE/"flags.patch"],cwd=src,check=True)
    for name in ("FileByte","Infix","Schedule","Original","Apply","Transaction","Run"):
        origin = PACKAGE/"one-byte" if name in ("FileByte","Infix") else HERE
        shutil.copyfile(origin/(name+".lean"), src/(name+".lean"))
    env = os.environ | {"LEAN_PATH":os.pathsep.join(map(str,(src,base)))}
    affected = {}
    for name in ["Patchelf.CLI.Flags","Patchelf.Main","FileByte","Infix","Schedule","Original","Apply","Transaction","Run"]:
        rel = name.replace(".","/")
        text = (src/(rel+".lean")).read_bytes()
        checked = sp.run([lean,"-DwarningAsError=true","-DmaxHeartbeats=200000","-o",rel+".olean",rel+".lean"],
                         cwd=src,env=env,capture_output=True,text=True)
        if checked.returncode:
            raise RuntimeError(checked.stdout+checked.stderr)
        deps = sp.check_output([lean,"--deps",rel+".lean"],cwd=src,env=env,text=True).splitlines()
        direct = sorted({str(Path(d).relative_to(p).with_suffix("")).replace("/",".")
                         for d in deps for p in (src,base) if Path(d).is_relative_to(p)})
        if name in changed:
            assert direct == sorted(table["modules"][name]["direct"])
        affected[name] = {"direct":direct,"source":digest(text),"physical":len(text.splitlines()),
                          "nonblank":sum(bool(s.strip()) for s in text.splitlines()),
                          "facets":{f.name[len(Path(rel).name):]:digest(f.read_bytes()) for f in (src/rel).parent.glob(Path(rel).name+".*") if f.suffix!=".lean"},
                          "axiomReport":checked.stdout.strip()}
    sp.run([lean.with_name("leanchecker"),"Patchelf.Main","Run","Original","Transaction"],cwd=src,env=env,check=True)
    names = ["FileByte.feasible","SourceWindow.preferred","SourceWindow.preferredSound","SourceWindow.preferredDomain",
             "SourceWindow.fromResources","SourceWindow.available","SourceWindow.common","SourceWindow.reading",
             "SourceWindow.proposal","SourceWindow.observers","SourceWindow.publish","Patchelf.CLI.commitChecked",
             "Patchelf.CLI.commitPrepared","Patchelf.CLI.flagFile","Patchelf.CLI.runFlags"]
    # Original and Run expose different 'main' constants. Audit each consumer in its own import.
    axiom = {}
    for top,constants in [("Run",[k for k in names if k!="SourceWindow.common"]),("Original",["SourceWindow.common"])]:
        audit = src/"Audit.lean"
        audit.write_text("import "+top+"\n"+"".join("#print axioms "+k+"\n" for k in constants))
        report=sp.check_output([lean,"-DwarningAsError=true",audit],cwd=src,env=env,text=True)
        assert all(k in report for k in constants)
        deps=set(x.strip() for group in re.findall(r"depends on axioms: \[(.*?)\]",report,re.S) for x in group.split(","))
        assert deps <= {"propext","Classical.choice","Quot.sound"}, deps
        axiom[top]=report.strip()
    rows = table["modules"]|affected
    def cost(roots):
        mods = set(roots)
        while True:
            grown = {d for n in mods for d in rows[n]["direct"]}
            if not grown-mods:
                break
            mods.update(grown)
        return [len(mods),sum(rows[n]["physical"] for n in mods),sum(rows[n]["nonblank"] for n in mods),
                sum(len(rows[n]["direct"]) for n in mods)]
    return src,env,{"product":table["source"],"sdk":table["sdk"],"parentFacets":sum(map(len,parent["facets"].values())),
                    "baseline":[table[k] for k in ["count","physical","nonblank","imports"]],
                    "roots":{",".join(rs):cost(rs) for rs in [["Patchelf.Main"],["Run"],["Original"],["Transaction"],["Patchelf.Main","Run","Transaction","Original"]]},
                    "recompiled":affected,"axioms":axiom}

def experiment(w,src,base,lean,env):
    controls = package.run(w,base,lean)
    assert controls == json.loads((PACKAGE/"windows.json").read_text())
    key, text = package.KEY, package.WANTED
    symbol = (key[1:]+b"-lib/path").decode()
    results, times = {}, {}
    sentinel = b"previous"
    def invoke(driver,args,environment):
        start = monotonic()
        run = sp.run([lean,"--run",driver,*map(str,args)],env=environment,capture_output=True,text=True)
        return run, round((monotonic()-start)*1000,1)
    stock = w/"Stock.lean"
    stock.write_text("import Patchelf.CLI.Flags\ndef main (args : List String) := Patchelf.CLI.runFlags args true\n")
    for label in ("overlap","separated"):
        origin = w/(label+".so")
        raw = origin.read_bytes()
        va = raw.index(key)
        template = w/(label+".template")
        source, _ = invoke(src/"Original.lean",[origin,template,text],env)
        assert source.returncode == 0, source.stderr
        assert template.read_bytes() == (w/(label+"-115-published")).read_bytes()
        before,_,_ = package.observations(origin,va,symbol)
        results[label+"-template"] = {"sha256":digest(template.read_bytes()),"original":digest(raw),"source":source.stdout.strip(),
                "changed":[i for i,(a,b) in enumerate(zip(raw,template.read_bytes(),strict=True)) if a!=b]}
        stockout = w/(label+".stock")
        stockout.write_bytes(sentinel)
        baseline,_ = invoke(stock,["--set-rpath",text,"--output",stockout,origin],os.environ|{"LEAN_PATH":str(base)})
        assert baseline.returncode == 0, baseline.stderr
        for mode,mask in [("default",191),("observe",191),("fallback",191),("fallback",127),("fallback",255),("veto",191)]:
            name = f"{label}-{mode}-{mask}"
            dest = w/name
            dest.write_bytes(sentinel)
            r,ms = invoke(src/"Run.lean",[mode,origin,dest,text,key.decode(),va,mask],env)
            succeed = mode=="default" or mode=="fallback" and (mask==127 or mask==191 and label=="separated")
            assert (r.returncode==0)==succeed,(name,r.stderr)
            data=dest.read_bytes()
            result={"exit":r.returncode,"stderr":r.stderr.strip(),"stdout":r.stdout.strip(),"sha256":digest(data),"size":len(data)}
            if succeed:
                window,f,path = package.observations(dest,va,symbol)
                nix,refs = package.registration(dest)
                assert (f,path,refs)==(42,text,[])
                result.update(liveWindow=window.hex(),call=f,path=path,registration=nix,references=refs)
                if mode=="default":
                    assert data == stockout.read_bytes() and window!=before
                else:
                    assert (window[:31],window[31]&mask,window[32:])==(before[:31],before[31]&mask,before[32:])
                    changes=[i for i,(a,b) in enumerate(zip(template.read_bytes(),data,strict=True)) if a!=b]
                    assert changes==[va] and window[31]==(51 if mask==191 else 243)
                    result.update(templateDelta=changes)
            else:
                assert data==sentinel and ("package veto" if mode=="veto" and label=="separated" else "changed enrolled package window") in r.stderr
            results[name]=result
            times[name]=ms
        assert origin.read_bytes()==raw
    original=w/"header.so"
    raw=bytearray((w/"separated.so").read_bytes())
    raw[482]=51
    original.write_bytes(raw)
    for va in (56,58):
        before,_,_ = package.observations(original,va,symbol)
        for mask in (0,255):
            name=f"header-{va}-{mask}"
            dest=w/name
            dest.write_bytes(sentinel)
            r,ms=invoke(src/"Transaction.lean",[original,dest,text,key.decode(),va,mask],env)
            assert r.returncode==0 and "preparedExact=true" in r.stdout,(name,r.stderr)
            after,f,path=package.observations(dest,va,symbol)
            assert (after,f,path)==(before,42,text)
            refs=package.registration(dest)[1]
            assert refs==[] and package.KEY not in dest.read_bytes()
            results[name]={"exit":0,"sha256":digest(dest.read_bytes()),"stdout":r.stdout.strip(),"call":f,"references":refs}
            times[name]=ms
        assert results[f"header-{va}-0"]["sha256"]==results[f"header-{va}-255"]["sha256"]
    rejected = w/"Wrong.lean"
    incumbent = (src/"Run.lean").read_text()
    old = "then some goal"
    assert incumbent.count(old)==1
    rejected.write_text(incumbent.replace(old,"then some (if mode == \"fallback\" then fun input _ => pure (some (input.set! 482 51)) else goal)"))
    origin=w/"separated.so"
    candidate=w/"wrong-requested-path.so"
    raw=bytearray(origin.read_bytes())
    raw[482]=51
    candidate.write_bytes(raw)
    window,f,path=package.observations(candidate,482,symbol)
    before,_,_=package.observations(origin,482,symbol)
    assert (window[:31],window[31]&191,window[32:]) == (before[:31],before[31]&191,before[32:])
    refs=package.registration(candidate)[1]
    assert refs==[] and f==42 and path!=text and package.KEY not in raw
    dest=w/"wrong-requested-path-destination"
    dest.write_bytes(sentinel)
    r,ms=invoke(rejected,["fallback",origin,dest,text,key.decode(),482,191],env)
    assert r.returncode==1 and "published search path or retained names differ from the request" in r.stderr
    assert dest.read_bytes()==sentinel
    results["wrong-requested-path"]={"exit":r.returncode,"stderr":r.stderr.strip(),"actualSearch":path,
        "sha256":digest(candidate.read_bytes()),"destination":digest(dest.read_bytes()),"references":refs,
        "call":f,"driverSource":digest(rejected.read_bytes())}
    times["wrong-requested-path"]=ms
    # The package observer already accepts the incumbent on an ordinary identity request.
    # A throwing alternative must remain unevaluated.
    origin=w/"separated-fallback-191"
    dest=w/"unused"
    dest.write_bytes(sentinel)
    r,ms=invoke(src/"Run.lean",["unused",origin,dest,text,key.decode(),482,191],env)
    assert r.returncode==0 and dest.read_bytes()==origin.read_bytes(),r.stderr
    results["eligible-first"]={"exit":0,"sha256":digest(dest.read_bytes()),"stdout":r.stdout.strip(),"stderr":r.stderr.strip()}
    times["eligible-first"]=ms
    return {"controls":results,"independentPublishedInputs":list(controls)},times

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("base",type=Path,help="verified original 15113183 flat VM")
    ap.add_argument("lean",type=Path,help="pinned SDK lean executable")
    ap.add_argument("--record",type=Path)
    ap.add_argument("--reading",action="store_true",help="also certify the source-derived fresh package read")
    a=ap.parse_args()
    os.environ["PATH"]=str(a.lean.resolve().parent)+":/nix/var/nix/profiles/default/bin:"+os.environ["PATH"]
    root=Path(os.environ.get("TMPDIR","/tmp"))
    with TemporaryDirectory(prefix="source-window-replay-",dir=root) as tmp:
        w=Path(tmp).resolve()
        src,env,proof=graph(w,a.base.resolve(),a.lean.resolve())
        case=w/"cases"
        case.mkdir()
        data,ms=experiment(case,src,a.base.resolve(),a.lean.resolve(),env)
        result={"build":proof}|data
        expected=HERE/"verified.json"
        if a.reading:
            assert result==json.loads(expected.read_text())
            import reader
            result=reader.run(w,case,[src,a.base.resolve()],env,a.lean.resolve(),result,digest)
            expected=HERE/"reader.json"
        if a.record:
            a.record.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
        else:
            assert result==json.loads(expected.read_text())
        print(json.dumps({"caseMilliseconds":ms,"roots":proof["roots"]},sort_keys=True))
