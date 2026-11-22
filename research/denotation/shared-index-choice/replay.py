"""Authenticate the 146-module parent, rebuild its reverse, and run both actual CLIs."""
import concurrent.futures
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
RESEARCH = REPO / "research"
BASE = "fabc9946909fcef9f580669727a660fcfb23b0ac"
PARENT = next(RESEARCH.rglob("normal-native-fabc99469/retained-bootstrap/bindings.json.gz"))
COMMON = next(RESEARCH.rglob("common-indices/ChoiceProof.lean")).parent
ADD = next(RESEARCH.rglob("add-rpath-composition/role-transfer/common-index/replay.py")).parent
MOD = "Patchelf.Elf.PathIndexAssignments"
STRICT = ["-j1", "-DwarningAsError=true", "-DmaxHeartbeats=200000"]
sha = lambda b: hashlib.sha256(b).hexdigest()
sys.dont_write_bytecode = True


def blob(rev, path):
    return sp.check_output(["git", "-C", REPO, "show", f"{rev}:{path}"])


def run(sdk, base, work):
    old = json.load(gzip.open(PARENT))["recorded_original_modules"]
    graph = json.load(gzip.open(PARENT.parents[2] / "bindings.json.gz"))["joined"]
    rev = {MOD}
    while (extended := rev | {k for k in old if rev.intersection(graph[k]["direct"])}) != rev:
        rev = extended
    assert len(rev) == 19 and len(old) == 146
    stage = work / "new"
    stage.mkdir()
    (work / "version").write_bytes(blob(BASE, "version"))
    files = {}
    for k, v in old.items():
        stem = k.replace(".", "/")
        for ext, h in {".lean": v["source"], **v["facets"]}.items():
            name = stem + ext
            source, target = base / name, stage / name
            assert sha(source.read_bytes()) == h, name
            if k.startswith("Patchelf.") and ext == ".lean":
                assert sha(blob(BASE, "lean/" + name)) == h, name
            if ext == ".lean" or k not in rev:
                target.parent.mkdir(parents=True, exist_ok=True)
                if k == MOD and ext == ".lean":
                    shutil.copyfile(source, target)
                else:
                    try:
                        os.link(source, target)
                    except OSError:
                        shutil.copyfile(source, target)
        files[k] = Path(*k.split(".")).with_suffix(".lean")
    sp.run(["patch", "-s", "-p1", "-i", HERE / "core.patch"], cwd=stage, check=True)
    env = {k: v for k, v in os.environ.items() if k not in ("LD_PRELOAD", "LD_LIBRARY_PATH", "LD_AUDIT", "PATCHELF_DEBUG")}
    env.update(LEAN_PATH=str(stage), PATH=str(sdk)+os.pathsep+env["PATH"])
    def command(args, **kwargs):
        return sp.run(args, cwd=stage, env=env, check=True, **kwargs)
    todo = set(rev)
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        while todo:
            ready = [k for k in sorted(todo) if not todo.intersection(graph[k]["direct"])]
            assert ready
            list(pool.map(lambda k: command([sdk / "lean", *STRICT, "-o", files[k].with_suffix(".olean"), files[k]]), ready))
            todo.difference_update(ready)
    for name in ("Exact", "ChoiceProof"):
        shutil.copyfile(HERE / (name + ".lean"), stage / (name + ".lean"))
        command([sdk / "lean", *STRICT, "-o", name + ".olean", name + ".lean"])
        command([sdk / "leanchecker", "--fresh", name])
    audit=stage/"Axioms.lean"
    ns="Patchelf.Elf.ClassView.PathIndex."
    ne="Patchelf.CLI.NeededIndex."
    names=["exactPath","exactNeeded"]+[ns+n for n in ("choose","chooseImpl","choose_eq_chooseImpl","choose_sound","choose_of_candidate")]+[ne+n for n in ("feasible","selected","retain","jointFeasible")]
    audit.write_text("import Exact\nimport ChoiceProof\n"+"".join("#print axioms "+n+"\n" for n in names))
    report=command([sdk/"lean",*STRICT,audit.name],capture_output=True,text=True).stdout
    for line in report.splitlines():
        if "depends on axioms:" in line:
            assert set(line.split("[",1)[1].rstrip("]").split(", ")) <= {"propext","Classical.choice","Quot.sound"}, line
    assert len(report.splitlines())==len(names)
    command([sdk / "leanchecker", "--fresh", "Patchelf.Main"])
    for k in old:
        got=command([sdk/"lean","--deps",files[k]],capture_output=True,text=True).stdout.splitlines()
        edges=sorted({".".join(Path(x).relative_to(stage).with_suffix("").parts)
                      for x in got if Path(x).is_relative_to(stage)})
        assert edges==sorted(graph[k]["direct"]),(k,edges)
    return controls(sdk,base,stage,work,old,graph,rev,files,env)


def controls(sdk,base,stage,work,old,graph,rev,files,env,*,direct=True):
    # Sources for NEEDED come from the two original archived ELF files.
    inputs = work / "inputs"
    inputs.mkdir()
    stem = str(COMMON.parent.relative_to(REPO))
    def extract(rel, names):
        with tarfile.open(fileobj=io.BytesIO(blob("309d0736",stem+"/"+rel)),mode="r:gz") as arc:
            for n in names:
                (inputs/n).write_bytes(arc.extractfile(n).read())
    extract("index-preference/inputs-outputs.tar.gz", ["witnessed", "witnessed-plain"])
    extract("inputs.tar.gz", ["short"])
    registered="research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/ordered-add/registered-batch/native-ceeccc32/grouped-inputs.tar.gz"
    with tarfile.open(fileobj=io.BytesIO(blob("b7fcc6ba2", registered)), mode="r:gz") as archive:
        for n in ["add-needed-anchor.2","add-needed-anchor-stripped.2"]:
            (inputs/n).write_bytes(archive.extractfile("data/"+n).read())
    sp.run([sys.executable, COMMON/"split.py"], cwd=inputs,check=True)
    runpy.run_path(str(ADD/"replay.py"))["generate"](inputs/"gnu")
    argv = work/"Main.lean"
    argv.write_text("import Patchelf.Main\n")
    results={}
    for tier in (base,stage):
        local=env|{"LEAN_PATH":str(tier)}
        pure=sp.check_output([sdk/"lean", *STRICT,"--run",HERE/"Encoded.lean"],env=local,text=True)
        assert len(pure.splitlines())==16
        facts=sp.run([sdk/"lean","--run",COMMON/"Existing.lean","short","witnessed.split"],cwd=inputs,env=local,capture_output=True,text=True,check=True).stdout
        packet=inputs / "out"
        oracle=sp.check_output([sdk/"lean","--run",COMMON/"workload/spelling-inverse/Oracle.lean","witnessed.split"],cwd=inputs,env=local,text=True)
        assert oracle == (COMMON/"workload/spelling-inverse/oracle.log").read_text()
        record={"encoded":pure.splitlines(),"original-readers":facts,"unreferenced-solver":oracle}
        for n,opts in {
            "gnu/aligned": ["--add-rpath","x"],"gnu/missing":["--add-rpath","x"],
            "witnessed":["--replace-needed","libbar.so","libfoo.so"],
            "witnessed-plain.split":["--replace-needed","libbar.so","libfoo.so"],
            "witnessed.split":["--replace-needed","libbar.so","libfoo.so"],
            "witnessed.no-common":["--replace-needed","libbar.so","libfoo.so"],
            "add-needed-anchor.2":["--replace-needed","libfoo.so","foo.so"],
            "add-needed-anchor-stripped.2":["--replace-needed","libfoo.so","foo.so"],
            "suffix":["--replace-needed","libfoo.so","foo.so"],
            "unreferenced":["--replace-needed","libbar.so","printf"]}.items():
            src=inputs/(n if n not in ("suffix","unreferenced") else "witnessed.split")
            packet.write_bytes(b"sentinel")
            q=sp.run([sdk/"lean","--run",argv,*opts,"--output",packet,src],cwd=inputs,env=local,capture_output=True,text=True)
            if q.returncode!=0: assert packet.read_bytes()==b"sentinel"
            record[n]=[sha(src.read_bytes()),q.returncode,q.stdout,q.stderr,sha(packet.read_bytes())]
        results["baseline" if tier==base else "candidate"]=record
    assert results["baseline"]==results["candidate"]
    one=results["candidate"]
    assert one["gnu/aligned"][4]=="ebc47eeb670bf6e6fa0d5ad269f3aff4bfce1a278bb9021bbbb68db194f6e250"
    assert [one[k][1] for k in ("gnu/missing","witnessed","witnessed-plain.split","witnessed.split","witnessed.no-common","suffix")]==[1,0,0,0,1,1]
    prior=json.loads((COMMON/"receipt.json").read_bytes())
    for n,expect in prior["suffix2"].items():
        assert one[n][1]==0 and one[n][4]==expect,(n,one[n])
    def lines(top):
        return sum(len((top/q).read_text().splitlines()) for q in files.values())
    record={"source":BASE,"reverse":sorted(rev),"modules":len(old),"edges":sum(len(graph[k]["direct"]) for k in old),
            "physical":[lines(base),lines(stage)],"outputs":one,
            "changedFacets":{k:{ext:sha((stage/(k.replace(".","/")+ext)).read_bytes()) for ext in old[k]["facets"]} for k in sorted(rev)}}
    if (HERE/"receipt.json").exists():
        reference=json.loads((HERE/"receipt.json").read_bytes())
        if direct: assert record==reference
        else: assert record["outputs"]==reference["outputs"] and record["physical"]==reference["physical"]
    return record


if __name__=="__main__":
    sdk,base=map(lambda s:Path(s).resolve(),sys.argv[1:3])
    if len(sys.argv)>3:
        # Explicit owner-controlled empty directory permits independent inspection.
        work=Path(sys.argv[3]).resolve()
        work.mkdir(exist_ok=False)
        result=run(sdk,base,work)
    else:
        with tempfile.TemporaryDirectory(prefix="cross-choice-") as tmp:
            result=run(sdk,base,Path(tmp))
    print(json.dumps(result,indent=2))
