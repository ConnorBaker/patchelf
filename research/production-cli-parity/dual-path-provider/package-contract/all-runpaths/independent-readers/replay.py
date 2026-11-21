"""Check original and two-index hypotheses against the same original and resulting ELF bytes."""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile

sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
parent=here.parent
repo=Path(subprocess.check_output(["git","-C",here,"rev-parse","--show-toplevel"],text=True).strip())
sys.path.insert(0,str(parent))
from graph import graph
from product import digest,product
from fixture import observe

sdk,editor=map(lambda p:Path(p).resolve(),sys.argv[1:3])
bound=json.loads((parent/"bindings.json").read_text())
sha027b="24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768"
with tempfile.TemporaryDirectory(prefix="independent-readers-") as tmp:
    w=Path(tmp)
    fresh=len(sys.argv)==3
    lower=w/"lower" if fresh else Path(sys.argv[3]).resolve()
    env=dict(os.environ,PATH=f"{sdk}:{os.environ['PATH']}",LEAN_PATH=str(lower))
    product(repo,sdk,lower,bound,fresh,env)
    if editor.suffix==".zst":
        subprocess.run(["zstd","-qd","-o",w/"editor",editor],check=True)
        editor=w/"editor"
        editor.chmod(0o755)
    assert digest(editor)==sha027b
    reports={"native":observe(w,editor),"compiler":subprocess.check_output(["cc","--version"],text=True).splitlines()[0],
             "linker":subprocess.check_output(["ld","--version"],text=True).splitlines()[0]}
    for label,case in reports["native"]["cases"].items():
        assert case["guest"]==["37","37"]
        assert all(case[key]==[0,"",""] for key in ("validate_source","validate_output","validate_ordinary","ordinary_force"))
        assert case["ordinary_same"]==(label!="path")
    baseline=None
    for variant in ["baseline","separate"]:
        stage=w/variant
        stage.mkdir()
        procenv=env|{"LEAN_PATH":f"{stage}:{lower}"}
        def run(args):
            return subprocess.check_output(args,cwd=stage,env=procenv,text=True).strip()
        def source(m,pin,folder):
            local=folder/(m+".lean")
            (stage/local.name).write_bytes(subprocess.check_output(["git","-C",repo,"show",pin+":"+str(local.relative_to(repo))]))
        mods=["Selected","Runtime","Qualify","Election","Decode","SourceAction","Package"]
        for m in mods:
            folder=parent if m not in ("Selected","Runtime","Qualify") else (
                parent.parents[1]/"normalize/selector" if m=="Selected" else parent.parent/"retag")
            source(m,"83a98b768",folder)
        if variant=="separate":
            run(["patch","-s","-p1","-i",here/"two-indices.patch"])
        for m in mods:
            msg=run([sdk/"lean","-DwarningAsError=true","-o",m+".olean",m+".lean"])
        run([sdk/"leanchecker","Package"])
        g=graph(["Package"],sdk,stage,lower)
        if variant=="baseline":
            assert all(bound[m]==row for m,row in g.items())
            baseline=g
        delta={m:{"source":r["source"],"interface":r["olean"],"old":baseline[m]["lines"],"new":r["lines"]}
               for m,r in g.items() if r["source"]!=baseline[m]["source"]}
        trials={}
        for label in ("control","split","path"):
            trials[label]=run([sdk/"lean","-DwarningAsError=true","--run",here/"Cases.lean",variant,label,
                               w/label,w/(label+".retag"),w/(label+".ordinary")])
        reports[variant]={"modules":len(g),"lines":sum(r["lines"] for r in g.values()),"delta":delta,"kernel":msg,"cases":trials}
        if variant=="baseline":
            source("Stored","29ab65ee9",parent/"stored-index")
            run([sdk/"lean","-DwarningAsError=true","-o","Stored.olean","Stored.lean"])
            reports["stored_29ab65ee9"]={label:run([sdk/"lean","-DwarningAsError=true","--run",here/"StoredCases.lean",
                                                   label,w/label,w/(label+".retag")]) for label in trials}
    print(json.dumps(reports,indent=2))
