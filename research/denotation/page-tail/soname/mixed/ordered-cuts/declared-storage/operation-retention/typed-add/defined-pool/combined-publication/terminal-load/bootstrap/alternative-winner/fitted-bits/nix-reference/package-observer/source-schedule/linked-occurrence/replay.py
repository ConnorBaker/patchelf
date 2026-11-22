"""Rebuild the symbol/observer join on the authenticated stored SET VM, then make and register fresh ELF files."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SCHEDULE = HERE.parent
PACKAGE = SCHEDULE.parent
RESEARCH = next(p for p in HERE.parents if p.name == "research")
sys.path[:0] = [str(PACKAGE), str(SCHEDULE)]
import overlap
import reader

sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
load_gz = lambda path: json.load(gzip.open(path))
NAMES = ["StringReads", "LinkedOccurrence", "OccurrenceAt", "EnrolledName",
         "Applied", "Try", "LinkedDelivery", "WholeName", "RegisteredSet"]

def build(work, sdk, base, warm=None):
    lean = sdk/"lean"
    previous = runpy.run_path(str(SCHEDULE/"returned-file/replay.py"))
    parent = previous["parent"]
    def with_paths(paths):
        return os.environ|{"LEAN_PATH":os.pathsep.join(map(str,paths)), "PATH":str(sdk)+":"+os.environ["PATH"]}
    flags=["-DwarningAsError=true","-DmaxHeartbeats=200000"]
    manifest=previous["product"]
    earlier=load_gz(SCHEDULE/"returned-file/verified.json.gz")
    if warm:
        lower, *inherited=warm
        assert sha(lean)==manifest["sdk"]
        original=load_gz(SCHEDULE.parents[2]/"ordinary-source/parent-vm.json.gz")["facets"]
        expected=original|{n:r["facets"] for n,r in manifest["recompiled"].items()} | {
            n:{".olean":r["olean"]} for n,r in (previous["proof"]["new"]|earlier["details"]).items()}
        for n,facets in expected.items():
            for ext,checks in facets.items():
                rel=n.replace(".","/")+ext
                selected=next(d/rel for d in [lower,*inherited] if (d/rel).is_file())
                assert sha(selected)==checks,(n,ext)
    else:
        product=work/"product"; product.mkdir()
        changed,_,compiled=parent["graph"](product,base,lean)
        assert compiled==manifest
        rd=work/"reader"; rd.mkdir()
        catalog=load_gz(SCHEDULE.parents[2]/"ordinary-source/validator-source.json.gz")
        (rd/"NoteMemoryView.lean").write_text(catalog["NoteMemoryView"])
        shutil.copyfile(reader.HEADER,rd/"HeaderByte.lean")
        for n in reader.NAMES[2:]:
            shutil.copyfile(SCHEDULE/(n+".lean"),rd/(n+".lean"))
        inherited=[rd,changed,base]
        for n in reader.NAMES:
            sp.run([lean,*flags,"-o",n+".olean",n+".lean"],cwd=rd,env=with_paths(inherited),capture_output=True,check=True)
        prior=work/"returned"; prior.mkdir()
        assert previous["check"](prior,sdk,inherited)==earlier
        lower=prior/"new"
    up=work/"linked"
    up.mkdir()
    tiers=[up,lower,*inherited]
    context=with_paths(tiers)
    shutil.copyfile(RESEARCH/"production-cli-parity/verdef-cleanup/StringReads.lean",up/"StringReads.lean")
    sp.run(["patch","--silent","-o",up/"Applied.lean",lower/"Applied.lean",HERE/"delivery.patch"],check=True)
    shutil.copyfile(lower/"Try.lean",up/"Try.lean")
    for n in NAMES[1:]:
        if n not in ("Applied","Try"):
            shutil.copyfile(HERE/(n+".lean"),up/(n+".lean"))
    bound={}
    for n in NAMES:
        f=up/(n+".lean")
        result=sp.run([lean,*flags,"-o",n+".olean",f.name],cwd=up,env=context,text=True,capture_output=True)
        if result.returncode: raise RuntimeError(result.stdout+result.stderr)
        deps=sp.check_output([lean,"--deps",f.name],cwd=up,env=context,text=True).splitlines()
        direct=sorted({str(Path(q).relative_to(t).with_suffix("")).replace("/",".")
                      for q in deps for t in tiers if Path(q).is_relative_to(t)})
        bound[n]={"source":sha(f),"olean":sha(up/(n+".olean")),"direct":direct,"physical":len(f.read_text().splitlines())}
    sp.run([sdk/"leanchecker","RegisteredSet","WholeName"],cwd=up,env=context,check=True)
    audit=sp.check_output([lean,*flags,HERE/"Audit.lean"],cwd=up,env=context,text=True).strip()
    rows=previous["bootstrap"]|manifest["recompiled"]|previous["proof"]["new"]|earlier["details"]|bound
    def cost(roots):
        names=set(roots)
        while new:={d for n in names for d in rows[n]["direct"]}-names:
            names.update(new)
        return [len(names),sum(rows[n]["physical"] for n in names),sum(len(rows[n]["direct"]) for n in names)]
    kept=["Patchelf.Main","Run","Transaction","Original","AcquireWindow","Try"]
    return context,{"signed":bound,"axioms":audit,"priorMatched":earlier["matched"],
                    "matched":cost(kept+["RegisteredSet","WholeName"]),"endpoint":cost(["LinkedDelivery"]),
                    "tableProof":cost(["WholeName"]),"command":cost(["RegisteredSet"])},previous

def run(work, sdk, env, prior, roster):
    sdk=sdk.resolve()
    previous=work/"inputs"
    previous.mkdir()
    srcs=prior["cases"](previous)
    sp.run([sys.executable,PACKAGE.parent/"make.py",previous],cwd=RESEARCH.parent,check=True)
    for name in ("all32","last31"): srcs[name]=previous/(name+".so")
    # Only the auxiliary comparator uses 9bb. Its elected reader is identical to the 6b72 implementation.
    parent=load_gz(PACKAGE.parents[1]/"soname-slot/acquisition/cleanup/supported-entry/bindings.json.gz")["parent"]
    def source(rev,module):
        return sp.check_output(["git","-C",RESEARCH,"show",rev+":lean/Patchelf/Elf/"+module+".lean"])
    for module in ("StoredRunpathReader","PathSymbolNames"):
        assert source("6b72ff131",module)==source("9bb86b93a",module)
    for name in (b"nameReads",b"prepare",b"pools"):
        import re
        pattern=rb"(?ms)^def "+name+rb" .*?(?=^def |^/--|^end )"
        assert re.search(pattern,source("6b72ff131","MappedPathSet")).group()==re.search(pattern,source("9bb86b93a","MappedPathSet")).group()
    assert len(parent)==148
    for module,facets in parent.items():
        for suffix,checksum in facets.items():
            assert sha(roster/(module.replace(".","/")+suffix))==checksum
    key=overlap.KEY.decode()
    fixtures=json.loads((previous/"geometry.json").read_text())
    results={}
    oldHash=overlap.TARGET
    short=key[1:]+"-lib/path"
    a=bytearray(srcs["separated"].read_bytes())
    shoff=struct.unpack_from("<Q",a,40)[0]
    struct.pack_into("<I",a,shoff+2*64+40,9)
    srcs["redirected"]=previous/"redirected.so"
    srcs["redirected"].write_bytes(a)
    cases=[
        ("all32","all32",456,0,fixtures["all32"]["export"],2,1,"enrolled linked symbol contains",False),
        ("last31","last31",456,191,fixtures["last31"]["export"],2,1,"",True),
        ("separated","separated",482,191,short,2,1,"",True),
        ("overlap191","overlap",482,191,short,2,1,"no admissible value",False),
        ("overlap0","overlap",482,0,short,2,1,"",True),
        ("namedZero","separated",482,0,short,2,0,"unnamed enrolled symbol",False),
        ("wrongName","separated",482,0,"unregistered",2,1,"original linked symbol differs",False),
        ("redirected","redirected",482,191,short,2,1,"original",False)]
    for label,which,va,mask,spelling,t,r,why,success in cases:
        src=srcs[which]
        dest=work/(label+".result")
        dest.write_bytes(b"previous")
        driver=sp.run([sdk/"lean","-DwarningAsError=true",HERE/"RegisteredSet.lean"],env=env|{
            "PATCHELF_REGISTERED_ARGS":"\n".join(map(str,[src,dest,spelling,t,r,va,mask,key,overlap.WANTED]))},
            capture_output=True,text=True,check=True)
        log=(driver.stdout+driver.stderr).strip()
        if success:
            assert log=="runFlags exit 0",(label,log)
        else:
            assert "runFlags exit 1" in log and why in log and dest.read_bytes()==b"previous",(label,log)
        actual=sp.run([sdk/"lean","-DwarningAsError=true",HERE/"InvalidLink.lean"],env=env|{"PATCHELF_LINK_SOURCE":str(src),"PATCHELF_LINK_ROW":str(r)},
                      capture_output=True,text=True,check=True).stdout.strip()
        cname=fixtures[which]["export"] if which in fixtures else short
        before,call,search=overlap.observations(src,va,cname)
        assert call==42 and search!=overlap.WANTED
        raw={"source":sha(src),"destination":sha(dest),"mask":mask,"va":va,"tabOrd":t,"row":r,"enrolledName":spelling,
             "command":log,"actualOriginalRow":actual,"originalCall":call,"oldSearch":search,"oldRegistration":overlap.registration(src)}
        assert raw["oldRegistration"][1]==[oldHash]
        if success:
            win,f,path=overlap.observations(dest,va,spelling)
            assert win[:31]==before[:31] and win[32:]==before[32:] and win[31]&mask==before[31]&mask
            assert f==42 and path==overlap.WANTED
            raw["freshCall"]=f;raw["freshSearch"]=path;raw["window"]=win.hex()
            raw["newRegistration"]=overlap.registration(dest)
            assert raw["newRegistration"][1]==[]
        if which in ("separated","overlap","all32","last31"):
            rows=sp.check_output([sdk/"lean","-DwarningAsError=true","--run",HERE/"Roster.lean",src,str(va)],
                                 env=env|{"LEAN_PATH":str(roster)},text=True).strip()
            raw["priorIndexedSource"]=rows
        results[label]=raw
    return results

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for key in ["sdk","original151","indexed9bb"]:
        ap.add_argument(key,type=Path)
    ap.add_argument("--warm",type=Path,nargs="+",help="Previously compiled returned-file tier followed by 95aaa reader, 4ccd compiler tiers, descending precedence. All old facets are authenticated.")
    ap.add_argument("--record",type=Path)
    a=ap.parse_args()
    with TemporaryDirectory(prefix="patchelf-linked-name-") as directory:
        w=Path(directory)
        env,builds,prior=build(w,a.sdk.resolve(),a.original151.resolve(),[x.resolve() for x in a.warm] if a.warm else None)
        results=run(w,a.sdk.resolve(),env,prior,a.indexed9bb.resolve())
    record={"build":builds,"cases":results}
    if a.record:
        a.record.write_bytes(gzip.compress((json.dumps(record,sort_keys=True,indent=2)+"\n").encode(),mtime=0))
    else:
        expected=load_gz(HERE/"verified.json.gz")
        for name,data in record["build"].items():
            assert data==expected["build"][name],("build",name,data,expected["build"][name])
        for label,case in record["cases"].items():
            for name,data in case.items():
                assert data==expected["cases"][label][name],(label,name,data,expected["cases"][label][name])
        assert record==expected
    print(builds["axioms"],builds["priorMatched"],builds["matched"],len(results))
