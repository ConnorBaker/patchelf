"""Fresh package leaves on the bound 17-module tier; no native compilation."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, tempfile
sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
parent = here.parent
repo = Path(subprocess.check_output(["git","-C",here,"rev-parse","--show-toplevel"],text=True).strip())
sys.path.insert(0,str(parent))
from graph import graph
from product import product
sdk,lower_arg,original,editor = sys.argv[1:]
sdk,original,editor = (Path(s).resolve() for s in (sdk,original,editor))
sha = lambda b: hashlib.sha256(b).hexdigest()
digest = lambda p: sha(p.read_bytes())
bound = json.loads((parent/"bindings.json").read_text())
with tempfile.TemporaryDirectory(prefix="package-query-") as directory:
    w = Path(directory)/"research"
    w.mkdir()
    cold = lower_arg == "-"
    lower = Path(directory)/"lower" if cold else Path(lower_arg).resolve()
    env = dict(os.environ, LEAN_PATH=f"{w}:{lower}",PATH=f"{sdk}:{os.environ['PATH']}")
    product(repo,sdk,lower,bound,cold,env | {"LEAN_PATH":str(lower)})
    def run(argv):
        return subprocess.check_output(argv,cwd=w,env=env,text=True)
    modules = ["Selected","Runtime","Qualify","Election","Decode","SourceAction","Package","Retained","Cases"]
    for name in modules:
        file = w/(name+".lean")
        if name in ("Retained","Cases"):
            file.write_bytes((here/file.name).read_bytes())
        else:
            group = parent if name not in ("Selected","Runtime","Qualify") else (
                    parent.parents[1]/"normalize/selector" if name=="Selected" else parent.parent/"retag")
            rel = (group/file.name).relative_to(repo)
            file.write_bytes(subprocess.check_output(["git","-C",repo,"show","83a98b768:"+str(rel)]))
        messages = run([sdk/"lean","-DwarningAsError=true","-o",file.with_suffix(".olean"),file])
        if name == "Retained": axioms=messages.strip().splitlines()
    run([sdk/"leanchecker","Retained"])
    closure=graph(["Retained"],sdk,w,lower)
    for m,record in closure.items():
        if m != "Retained": assert record==bound[m],m
    assert digest(original)=="7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519"
    if editor.suffix==".zst":
        subprocess.run(["zstd","-qd","-o",w/"editor",editor],check=True)
        editor=w/"editor"
        editor.chmod(0o755)
    assert digest(editor)=="24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768"
    sys.path.insert(0,str(parent.parents[1]))
    from installed_bash import dynamic, NEW
    import struct
    b=bytearray(original.read_bytes())
    rows,_=dynamic(b)
    z=next(i for i,(_,tag,_) in enumerate(rows) if tag==0)
    assert rows[z+1][1]==0
    index=next(idx for _,tag,idx in rows[:z] if tag==29)
    struct.pack_into("<QQ",b,rows[z][0],29,index)
    (w/"duplicate").write_bytes(b)
    run([editor,"--set-rpath",NEW,"--output",w/"start",w/"duplicate"])
    start=digest(w/"start")
    assert start=="bbfaf625233dca651b9f5f640a59d4d156e7ac20f27bab5e77f5e9e431260e5d"
    observed=run([sdk/"lean","-DwarningAsError=true","--run","Cases.lean",w/"start",w/"result"]).strip()
    output=digest(w/"result")
    assert output=="ef959fdcc13c4cf7cb220861d415140ff8702da63e84d42d78597d302eda55c6"
    print(json.dumps({"source":start,"output":output,"scope":closure["Retained"],"modules":len(closure),
        "physical":sum(r["lines"] for r in closure.values()),"axioms":axioms,"observed":observed},indent=2))
