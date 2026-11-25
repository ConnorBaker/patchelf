"""Compare the public source predicate to files and addresses read by a linked application."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from build import HERE, JOINT, SDK
from controls import sha, fixtures as source_fixtures

PUB = HERE.parents[1]/"publication"

def check(work,editor,graph,fixtures):
    native=editor/".lake/build/bin/patchelf"
    assert sha(native)==json.loads((HERE/"factored.json").read_text())["editor_sha256"]
    lib=Path(".lake/build/lib/lean")
    env=os.environ | {"PATH":str(SDK)+":"+os.environ["PATH"],"LEAN_PATH":os.pathsep.join(map(str,[work,graph,editor/lib,editor/"proofs"/lib,editor/"proofs/.lake/packages/batteries"/lib]))}
    subprocess.run(["leanchecker","--fresh","CallbackPublic"],env=env,check=True,cwd=work)
    (work/"AuditRoles.lean").write_text("import CallbackPublic\n"+"".join("#print axioms CallbackPublic."+n+"\n" for n in ["qualify","readFailure","refusal"]))
    audit=subprocess.run(["lean","AuditRoles.lean"],env=env,cwd=work,capture_output=True,text=True,check=True).stdout
    assert audit.count("[propext, Classical.choice, Quot.sound]")==3
    exact=json.loads((HERE/"cases.json").read_text())["request"]
    cases=work/"cases"
    for label in ("exact","gnu","edge2098","edge2099","overlong"):
        for force in (False,True):
            for explicit in (False,True):
                c=cases/f"{label}-{int(force)}-{int(explicit)}"
                c.mkdir(parents=True)
                shutil.copy2(fixtures/("vexe-bfd" if label=="gnu" else "vexe-lld"),c/"source")
                n={"overlong":3005,"edge2099":2099,"edge2098":2098}.get(label)
                (c/"path").write_text("/lib/"+"r"*(n-5) if n else exact)
                if force: (c/"force").touch()
                if explicit: (c/"explicit").touch()
    subprocess.run(["lean",HERE/"Predict.lean"],cwd=work,env=env|{"CALLBACK_ROLE_CASES":str(cases)},check=True)
    bounded=(JOINT.parent/"bounded.c").read_text()
    for role in ("RUNPATH","RPATH"):
        code=bounded.replace("case DT_RUNPATH:","case DT_"+role+":")
        subprocess.run(["cc","-Wall","-Werror","-x","c","-shared","-fPIC","-","-o",work/(role+".so")],input=code.encode(),check=True)
    root=json.loads((PUB.parent/"same-file.json").read_text())["original_table"]
    laws=graph if (graph/"CallbackPublic.lean").is_file() else editor/"proofs"
    roots=["CallbackPublic","CallbackSource","RootPath","Prior"]
    identity={m:{"source":sha(laws/(m+".lean")),"compiled":sha(graph/(m+".olean"))} for m in roots}
    return dict(native=sha(native),proof_sources=identity,cases=[ordinary(c,native,work,root) for c in sorted(cases.iterdir())],
                argv_positions=["bare","before","after"],axioms=audit.splitlines())

def ordinary(c,native,work,root):
    label=c.name.split("-")[0]
    force,explicit=((c/k).exists() for k in ["force","explicit"])
    flags=(["--force-rpath"] if force else [])+(["--page-size","65536"] if explicit else [])
    name=(c/"path").read_text()
    predicted=sha(c/"offer") if (c/"offer").exists() else None
    refused=(c/"refusal").exists()
    assert bool(predicted)==(label in ["exact","edge2098"]) and refused==(label in ["edge2099","overlong"])
    outputs=[]
    for pos in ("bare","before","after"):
        shutil.copy2(c/"source",c/"app")
        argv=flags+(["--print-rpath"] if pos=="before" else [])+["--set-rpath",name]+(["--print-rpath"] if pos=="after" else [])+["app"]
        cmd=subprocess.run([native,*argv],cwd=c,capture_output=True)
        assert cmd.returncode==int(refused) and cmd.stdout==(b"" if pos=="bare" else b"\n")
        if predicted: assert sha(c/"app")==predicted
        if refused: assert cmd.stderr==b"patchelf: no suitable startup DYNAMIC mapping\n" and sha(c/"app")==sha(c/"source")
        outputs.append(sha(c/"app"))
    assert len(set(outputs))==1
    readings=[]
    if predicted:
        for role in ["RPATH","RUNPATH"]:
            proc=subprocess.run([c/"app"],capture_output=True,check=True,
                env={"PATH":os.defpath,"LANG":"C","ORIGINAL_DYNAMIC_ROOT":str(root),"LD_PRELOAD":str(work/(role+".so"))})
            assert proc.stdout==b"42" and proc.stderr.endswith(b"]\n") and proc.stderr.startswith(b"bounded path [")
            readings.append(proc.stderr[len(b"bounded path ["):-2].decode())
        assert readings==(c/"roots").read_text().split("\n")
        assert readings==([name,"<absent>"] if force else ["<absent>",name])
    return dict(case=c.name,src=sha(c/"source"),request=sha(c/"path"),predicted=predicted,refused=refused,
                out=outputs[0],root_results=[s if s=="<absent>" else "requested" for s in readings])

if __name__=="__main__":
    with TemporaryDirectory(prefix="patchelf-role-law-") as temp:
        work=Path(temp)
        editor=Path(sys.argv[1]).resolve()
        graph=Path(sys.argv[2]).resolve() if len(sys.argv)>2 else editor/"proofs/.lake/build/lib/lean"
        sources=Path(sys.argv[3]).resolve() if len(sys.argv)>3 else source_fixtures(work/"originals")
        print(json.dumps(check(work,editor,graph,sources),indent=2))
