"""Build the historical joint editor and compare both source proofs on real originals."""
import gzip
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
a=runpy.run_path(str(HERE.parent/"aligned.py"))
controls=runpy.run_path(str(HERE/"controls/check.py"))
p,d=a["p"],a["k"]["d"]
WORDS=HERE.parents[3]/"meaning/JointWords.lean"


def env(work, root):
    e=work/"editor"
    return d["ENV"] | {"LEAN_PATH":os.pathsep.join(map(str,[root,work,e/".lake/build/lib/lean",
        e/"proofs/.lake/build/lib/lean",e/"proofs/.lake/packages/batteries/.lake/build/lib/lean"]))}


def compile(work, alternate):
    root=work/"codec" if alternate else work
    root.mkdir(exist_ok=True)
    files=[WORDS,HERE/"JointSource.lean"] if not alternate else [
        HERE/"library/PrefixRead.lean",HERE/"library/ScheduledRows.lean",HERE/"JointSource.lean"]
    for source in files:
        shutil.copyfile(source,root/source.name)
        if alternate and source.name=="JointSource.lean":
            d["call"](["patch","-s","-p1","-i",HERE/"codec.patch"],root)
        d["call"](["lean","-o",source.stem+".olean",source.name],root,env(work,root))
    (root/"Axioms.lean").write_text("import JointSource\n#print axioms JointSource.fromOriginal\n")
    axioms=subprocess.check_output(["lean","Axioms.lean"],cwd=root,env=env(work,root),text=True)
    assert "[propext, Classical.choice, Quot.sound]" in axioms and "sorryAx" not in axioms
    d["call"](["leanchecker","--fresh","JointSource"],root,env(work,root))


def predict(work, alternate):
    ps=work/("codec-predictions" if alternate else "predictions")
    ps.mkdir()
    base=env(work,work/"codec" if alternate else work)
    d["call"](["lean",HERE/"Predict.lean"],work,base|{"JOINT_INPUTS":str(work/"originals"),"JOINT_OUTPUTS":str(ps)})
    return ps


def inspect(work, exe):
    assert p["sha"](exe)==a["record"]["native"]["sha256"]
    cases={}
    for src in sorted((work/"originals").iterdir()):
        for force in (False,True):
            role="rpath" if force else "runpath"
            name=src.name+"-"+role
            predictions=[work/directory/name for directory in ("predictions","codec-predictions")]
            hashes=[p["sha"](f) if f.exists() else None for f in predictions]
            assert hashes[0] == hashes[1], (name,hashes)
            readings={"input":p["sha"](src),"offer":hashes[0]}
            for i,(first,second) in enumerate(((p["path"],p["flags"]),(p["flags"],p["path"]))):
                target=work/"public-prediction-check"
                shutil.copyfile(src,target)
                argv=(["--force-rpath"] if force else [])+first+second
                proc=p["run"](exe,*argv,target,check=False)
                assert proc.stdout==b"" and proc.returncode in (0,1)
                delivered=p["sha"](target)
                if proc.returncode: assert delivered==readings["input"]
                readings[str(i)]={"argv":argv,"exit":proc.returncode,"file":delivered,"error":proc.stderr.decode().strip()}
            assert readings["0"]["exit"]==readings["1"]["exit"] and readings["0"]["file"]==readings["1"]["file"]
            cases[src.name+"/"+role]=readings
    with gzip.open(HERE/"controls/results.json.gz") as file:
        independent=json.load(file)["cases"]
    for name,other in independent.items():
        actual=cases[name+"/runpath"]
        observed=other["schedules"]["joint"][0]
        assert other["sha256"]==actual["input"]
        assert (observed["exit"],observed["after"])==(actual["0"]["exit"],actual["0"]["file"])
    return cases


def report(work, exe):
    prior=json.load(gzip.open(p["HERE"]/"joint-result.json.gz"))["native"]
    assert p["sha"](exe)==prior["sha256"]
    cost=p["h"]["cost"](exe)
    assert all(cost[k]==prior[k] for k in ("lines","source_bytes"))
    def price(files):
        sources=[{"file":f.name,"sha256":p["sha"](f),"lines":len(f.read_bytes().splitlines()),
                  "bytes":f.stat().st_size} for f in files]
        return {"sources":sources,"lines":cost["lines"]["total"]+sum(s["lines"] for s in sources),
                "bytes":cost["source_bytes"]["total"]+sum(s["bytes"] for s in sources)}
    return {"native":prior,"cost":price([WORDS,HERE/"JointSource.lean"]),
            "codec_cost":price([WORDS,HERE/"library/PrefixRead.lean",HERE/"library/ScheduledRows.lean",work/"codec/JointSource.lean"]),
            "cases":inspect(work,exe),"predictor_sha256":p["sha"](HERE/"Predict.lean"),"codec_patch":p["sha"](HERE/"codec.patch")}


if __name__=="__main__":
    if len(sys.argv) not in (2,3): raise SystemExit("usage: inner.py INNER.json [PUBLIC.json]")
    dest=Path(sys.argv[1]).resolve()
    with TemporaryDirectory(prefix="patchelf-two-row-source-") as tmp:
        work=Path(tmp)
        _,exe=a["binaries"](work)
        d["call"]([sys.executable,"-B",p["meaning"]/"audit.py",work/"editor"],work)
        controls["prepare"](work,exe)
        for alternate in (False,True):
            compile(work,alternate)
            predict(work,alternate)
        dest.write_text(json.dumps(report(work,exe),indent=2,sort_keys=True)+"\n")
        if len(sys.argv)==3:
            assert p["sha"](dest)==p["sha"](HERE/"inner.json")
            check=runpy.run_path(str(HERE/"public.py"))["check"]
            direct=check(work,None,work/"originals",None)
            codec=check(work,None,work/"originals",work/"codec")
            assert direct==codec
            Path(sys.argv[2]).write_text(json.dumps(codec,indent=2,sort_keys=True)+"\n")
