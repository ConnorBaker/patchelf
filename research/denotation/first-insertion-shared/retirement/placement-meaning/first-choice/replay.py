"""Check the bounded first choice against an ordinary editor and native readers on the same originals."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
FIX=runpy.run_path(str(HERE.parent/"feasible-prefix/replay.py"))
BUILD=runpy.run_path(str(HERE.parent/"release/replay.py"))
ASSEMBLE=runpy.run_path(str(HERE/"assemble.py"))["build"]
PIN="fa3251dfe37e043c824b2772552e9371ec28784602e2cbcace597c31015f6bc5"
COMBINED="ed7b3c073f47a1feb3093634c74ef72ee204d86632b1e7dec496472f36d058e5"
sha=FIX["digest"]


def check(editor,work,fresh=True):
    binary=editor/".lake/build/bin/patchelf"
    combined=sha(binary)==COMBINED
    assert combined or sha(binary)==PIN
    leans=[work,editor/".lake/build/lib/lean",editor/"proofs/.lake/build/lib/lean",
           editor/"proofs/.lake/packages/batteries/.lake/build/lib/lean"]
    env=BUILD["env"]|{"LEAN_PATH":os.pathsep.join(map(str,leans))}
    def lean(*args,**kw):
        return subprocess.run(args,cwd=work,env=env,check=True,capture_output=True,text=True,**kw).stdout
    ASSEMBLE(editor,work)
    modules=["Choice","Source","FromGap","Command"]
    for mod in modules:
        if mod!="Source": shutil.copyfile(HERE/(mod+".lean"),work/(mod+".lean"))
        lean("lean","-DwarningAsError=true","-o",mod+".olean",mod+".lean")
    if fresh: lean("leanchecker","--fresh","Command")
    roots=("factor","acquired","publishes","pageRefusal","atGap","noGap")
    (work/"Axioms.lean").write_text("import Command\n"+"\n".join("#print axioms FirstChoice."+name for name in roots)+"\n")
    axioms=lean("lean","Axioms.lean").splitlines()
    assert axioms==[f"'FirstChoice.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in roots]
    orig=work/"fixtures"; orig.mkdir()
    FIX["fixtures"](orig)
    cases=work/"cases"; cases.mkdir()
    env["FIRST_CHOICE_CASES"]=str(cases)
    # gap is nominated from an independent package observation, before invoking the predictor.
    deck=[("load","pair-load",512,False,False),("later","pair-load",768,False,False),("vers","pair-version",632,False,False),
          ("page","pair-load",512,False,False),("shadowed","pair-load",8,True,False),("together","pair-both",512,False,False),("separate","vexe-lld",8,True,True)]
    for name,source,gap,split,force in deck:
        d=cases/name; d.mkdir();shutil.copy2(orig/source,d/"original")
        path=("$ORIGIN/"+"r"*(8192-8)) if name=="separate" else FIX["req"]
        (d/"path").write_text(path); (d/"gap").write_text(str(gap))
        if name=="page": (d/"page").write_text("131072")
        if split: (d/"separate").touch()
        if force: (d/"force").touch()
    lean("lean","-DwarningAsError=true",str(HERE/"Checks.lean"))
    log={}
    for case,_,gap,split,force in deck:
        d=cases/case; path=(d/"path").read_text()
        resources=[]
        for entry in (d/"gaps").read_text().splitlines():
            if entry=="-": resources.append(None);continue
            count,first,stop,eligible=entry.split(" ",3)
            resources.append(dict(count=int(count),start=int(first),stop=int(stop),eligible=ast.literal_eval(eligible)))
        raw=sha(d/"unranked") if (d/"unranked").exists() else None
        published=sha(d/"publication") if (d/"publication").exists() else None
        refusal=(d/"refusal").exists()
        assert bool(published)==(case in ("load","vers") or case=="separate" and combined)
        assert refusal==(case=="together" or case=="separate" and not combined)
        page_refusal=(d/"page-refusal").exists()
        assert page_refusal==(case=="page")
        assert (d/"public-refusal").exists()==(page_refusal or refusal)
        originals=sha(d/"original")
        original_load=FIX["image"](d/"original")["load"]
        displacement=lambda file: original_load-FIX["image"](file)["load"]
        guest=subprocess.check_output([d/"original"],cwd=d).decode().strip()
        free_guest=None
        if raw:
            (d/"unranked").chmod(0o755)
            free_guest=subprocess.check_output([d/"unranked"],cwd=d).decode().strip()
            assert free_guest==guest and displacement(d/"unranked")==gap
            assert subprocess.check_output([binary,"--print-rpath",d/"unranked"])==path.encode()+b"\n"
        outputs=[]
        for after in (False,True):
            shutil.copy2(d/"original",d/"app")
            edit=(["--force-rpath"] if force else [])+(["--page-size","131072"] if case=="page" else [])+["--set-rpath",path]
            args=(edit+["--print-rpath"]) if after else (["--print-rpath"]+edit)
            cmd=subprocess.run([binary,*args,"app"],cwd=d,capture_output=True)
            digest=sha(d/"app")
            assert cmd.stdout==b"\n" and cmd.returncode==int(refusal or page_refusal)
            assert cmd.stderr==(b"patchelf: no suitable startup DYNAMIC mapping\n" if refusal or page_refusal else b"")
            assert subprocess.check_output([d/"app"],cwd=d).decode().strip()==guest
            if published: assert digest==published==raw
            if refusal or page_refusal: assert digest==originals and raw is None
            if case=="later": assert raw and raw!=digest and not published
            if case=="shadowed": assert (raw is not None)==combined and raw!=digest and not published
            outputs.append(digest)
        assert len(set(outputs))==1
        actual_gap=displacement(d/"app")
        assert actual_gap==(0 if refusal or page_refusal else 512 if case in ("later","shadowed") else gap)
        log[case]=dict(page_refusal=page_refusal,explicit_page=131072 if case=="page" else None,exit=cmd.returncode,stderr=cmd.stderr.decode(),actual_gap=actual_gap,input=originals,request_sha256=hashlib.sha256(path.encode()).hexdigest(),request_bytes=len(path.encode()),
                       gap=gap,role="RPATH" if force else "RUNPATH",separate=split,observed=guest,unranked_program=free_guest,resources=resources,
                       unranked=raw,published=published,refusal=refusal,native_output=outputs[0])
    assert log["later"]["native_output"]==log["load"]["published"]
    left=log["load"]["resources"][0];right=log["vers"]["resources"][0];both=log["together"]["resources"][0]
    assert (left["start"],right["start"],both["start"])==(464,464,464) and {left["count"],right["count"],both["count"]}=={241}
    assert set(left["eligible"]).isdisjoint(right["eligible"]) and not both["eligible"]
    return dict(native=sha(binary),production_source=sha(editor/"Editor/FirstRunpath.lean"),cases=log,axioms=axioms,
                sources={m:sha(work/(m+".lean")) for m in modules},theory={m:[len((work/(m+".lean")).read_bytes().splitlines()),
                         (work/(m+".lean")).stat().st_size] for m in modules})

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("editor",type=Path)
    a=p.parse_args()
    with TemporaryDirectory(prefix="patchelf-first-selection-") as td:
        print(json.dumps(check(a.editor.resolve(),Path(td)),sort_keys=True,indent=2))
