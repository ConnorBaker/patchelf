"""Replay the cleaned ordinary ADD continuation on the four checked GNU files."""
import argparse
import json
from pathlib import Path
import runpy
import shutil
import struct
import subprocess as sp

HERE = Path(__file__).resolve().parent
parent = runpy.run_path(str(HERE.parent / "replay.py"))
ROOT = parent["ROOT"]
SHA = parent["SHA"]
STORED = parent["STORED"]
LAW = STORED.parents[2] / "soname-slot/acquisition/cleanup/supported-entry/source-cleanup/PlanLaw.lean.in"
FILES = ["control","split","os-dirty","os-adjacent"]


def generated():
    s=parent["git"]("f64a5ad6781a5122084a318633b1fcadc381ebc5",ROOT/"lean/Patchelf/Elf/MappedPathSet.lean").decode()
    body=s.split("def cleanup (",1)[1].split("def finishChecked",1)[0]
    for old,new in [("Except String ByteArray := do","Except String (Option (Words × List Span)) := do"),
                    ("then return current","then return none"),
                    ("  DynamicRows.write current words reads","  return some (words,reads)")]:
        assert body.count(old)==1
        body=body.replace(old,new)
    law=parent["git"]("a04fb72af",LAW).decode()
    law=law.replace("(m d : Bool)","(m : Bool)").replace("hints m d","hints m").replace(
        "supported s m d","supported s m").replace("supported t m d","supported t m")
    return ("import Patchelf.Elf.MappedPathSet\nopen Patchelf Elf ClassView StoredNeeded\n"
            "namespace Patchelf.Elf.ClassView.MappedPathSet\ndef cleanPlan ("+body+
            "def perform (src : ByteArray) : Option (Words × List Span) → Except String ByteArray\n"
            "  | none => .ok src\n  | some (ws,rs) => DynamicRows.write src ws rs\n\n"+law)


def check(sdk, w, lib, env, receipt):
    def run(*argv):
        return sp.check_output(argv,cwd=w,env=env,text=True)
    (w/"CleanPlan.lean").write_text(generated())
    for name in ["Cleaned","RefusalCase","CleanupCase"]:
        shutil.copyfile(HERE/(name+".lean"),w/(name+".lean"))
    rows={}
    for name in ["CleanPlan","Cleaned","RefusalCase","CleanupCase"]:
        f=w/(name+".lean")
        run(sdk/"lean","-DwarningAsError=true","-o",name+".olean",f.name)
        direct=[]
        for dep in run(sdk/"lean","--deps",f.name).splitlines():
            p=Path(dep)
            if p.is_relative_to(lib): d=p.relative_to(lib)
            elif p.is_relative_to(w): d=p.relative_to(w)
            else: continue
            direct.append(str(d.with_suffix("")).replace("/","."))
        rows[name]=dict(source=SHA(f.read_bytes()),direct=sorted(set(direct)),physical=len(f.read_bytes().splitlines()),
                        olean=SHA((w/(name+".olean")).read_bytes()))
    run(sdk/"leanchecker",*rows)
    audit=(w/"Audit.lean").read_text().replace("import SourceCase","import CleanupCase")
    a=audit.index("  let owners :="); b=audit.index("  let mut n",a)
    audit=audit[:a]+"  let owners := [`CleanPlan,`Cleaned,`CleanupCase,`RefusalCase].filterMap env.getModuleIdx?\n  unless owners.length == 4 do throwError \"missing module\"\n"+audit[b:]
    (w/"FinalAudit.lean").write_text(audit)
    std=run(sdk/"lean","-DwarningAsError=true","FinalAudit.lean").strip()
    for name,offset in [("os-dirty",65626),("os-adjacent",65633)]:
        image=bytearray((w/"control").read_bytes())
        base,=struct.unpack_from("<Q",image,32)
        p=base+4*56
        assert struct.unpack_from("<I",image,p)[0]==0x6474e551
        struct.pack_into("<IIQQQQQQ",image,p,0x60000042,4,offset,0,0,1,1,1)
        (w/name).write_bytes(image)
    overlap=bytearray((w/"control").read_bytes())
    old_size=struct.unpack_from("<Q",overlap,40)[0]+12*64+32
    assert struct.unpack_from("<Q",overlap,old_size)[0]==45
    struct.pack_into("<Q",overlap,old_size,46)
    (w/"overlap").write_bytes(overlap)
    trace=run(sdk/"lean","-DwarningAsError=true","--run","CleanupCase.lean",*FILES,"overlap").splitlines()
    assert (w/"overlap.final").read_bytes()==b"sentinel"
    def sums(sf):return {n:SHA((w/(n+sf)).read_bytes()) for n in [*FILES,"overlap"]}
    def count(names):
        # Both extensions attach to OriginalCaller; CleanPlan's product import already belongs to Main.
        m,loc,edges=receipt["counts"]["OriginalCaller"]
        return [m+len(names),loc+sum(rows[n]["physical"] for n in names),edges+sum(len(rows[n]["direct"]) for n in names)]
    assert rows["Cleaned"]["direct"]==["CleanPlan","OriginalCaller"]
    assert rows["CleanupCase"]["direct"]==["RefusalCase"] and rows["RefusalCase"]["direct"]==["Cleaned"]
    assert rows["CleanPlan"]["direct"]==["Patchelf.Elf.MappedPathSet"]
    result=dict(bounds=rows,std=std,pin=receipt["product"],source=sums(""),public=sums(".final"),trace=trace,
                maintainedMainAndCleaned=count(["Cleaned","CleanPlan"]),withCase=count(list(rows)))
    return result


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("sdk_bin",type=Path);p.add_argument("--warm",type=Path)
    p.add_argument("--record",type=Path)
    a=p.parse_args(); sdk=a.sdk_bin.resolve()
    def verify(w,lib,env,receipt):
        result=check(sdk,w,lib,env,receipt)
        if a.record: a.record.write_text(json.dumps(result,indent=2)+"\n")
        else: assert result==json.loads((HERE/"verified.json").read_text())
        print(json.dumps(result,indent=2))
    parent["main"](sdk,a.warm and a.warm.resolve(),None,verify)
