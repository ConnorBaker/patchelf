"""Reconstruct the strict source and compiler bindings, then run both public choices."""
import argparse
import concurrent.futures
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import tempfile
from native import digest, experiment, fixtures, loader

HERE=Path(__file__).resolve().parent
REV="87ba100f819600db5669374704b29fcd6ab052b1"
LEDGER=HERE/"../licensed-add/uniform-dispatch/priority/field-licenses/remaining-metadata/assignment/normal-native-87ba100f8/main.json.gz"

def build(root, graph, sdk, repo, ledger, old=None):
    root.mkdir()
    env=dict(os.environ,PATH=str(sdk)+":"+os.environ["PATH"],LEAN_PATH=str(root))
    def lean(*args,**kw):
        return sp.run([sdk/"lean", "-j1","-DwarningAsError=true",*args],cwd=root,env=env,check=True,**kw)
    for name,row in graph.items():
        path=Path(*name.split(".")).with_suffix(".lean")
        target=root/path
        target.parent.mkdir(parents=True,exist_ok=True)
        if name.startswith("Patchelf."):
            data=sp.check_output(["git","-C",repo,"show",f"{REV}:lean/{path}"])
            assert digest(data)==ledger[name]["sourceSHA"]
        else:
            data=(HERE/path).read_bytes()
        target.write_bytes(data)
    if old:
        with (HERE/"proposal.patch").open("rb") as patch:
            sp.run(["patch","-s","-p1"],cwd=root,stdin=patch,check=True)
    def compile_one(name):
        row=graph[name]
        path=Path(*name.split("."))
        src=path.with_suffix(".lean")
        assert digest((root/src).read_bytes())==row["source"],name
        args=[]
        if row.get("packageSetup"):
            setup=root/(name+".json")
            setup.write_text(json.dumps(ledger[name]["setup"]))
            args=["--setup",setup]
        lean(*args,"-o",path.with_suffix(".olean"),src)
        for ext,h in row["facets"].items():
            assert digest((root/path).with_suffix(ext).read_bytes())==h,(name,ext)
        deps=lean("--deps",src,stdout=sp.PIPE,text=True).stdout.splitlines()
        reached={str(Path(x).resolve().relative_to(root).with_suffix("")).replace("/",".")
                 for x in deps if Path(x).resolve().is_relative_to(root)}
        assert reached==set(row["imports"]),(name,reached,row["imports"])
    remaining=set(graph)
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        while remaining:
            available=sorted(n for n in remaining if not remaining.intersection(graph[n]["imports"]))
            assert available
            list(pool.map(compile_one,available))
            remaining.difference_update(available)
    return env

def main():
    ap=argparse.ArgumentParser()
    cache=Path.home()/".cache/patchelf-research"
    ap.add_argument("--sdk",type=Path,default=cache/"sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin")
    ap.add_argument("--native",type=Path,default=cache/"verified-native/fcecbbb90c6d4bfa78cd845ff32135946fcaf1134fa868054aee15e349e42fd8/patchelf.zst")
    args=ap.parse_args()
    sdk=args.sdk.resolve()
    repo=Path(sp.check_output(["git","-C",HERE,"rev-parse","--show-toplevel"],text=True).strip())
    ledger=json.load(gzip.open(LEDGER))["modules"]
    graphs=json.load(gzip.open(HERE/"bindings.json.gz"))
    with tempfile.TemporaryDirectory(prefix="patchelf-two-consumers-") as tmp:
        root=Path(tmp)
        old,trial,data=root/"old",root/"trial",root/"inputs"
        first=build(old,graphs["old"],sdk,repo,ledger)
        second=build(trial,graphs["trial"],sdk,repo,ledger,old=old)
        shutil.copyfile(HERE/"SourceOffers.lean", trial/"SourceOffers.lean")
        sp.run([sdk/"lean","-DwarningAsError=true","-o","SourceOffers.olean","SourceOffers.lean"],
               cwd=trial,env=second,check=True)
        (trial/"Review.lean").write_text("import SourceOffers\nimport Migration\nimport Joint\n"
            "#print axioms JointIndex.registeredOffers\n#print axioms JointIndex.same_success\n")
        sp.run([sdk/"lean","-DwarningAsError=true","-o","Review.olean","Review.lean"],
               cwd=trial,env=second,check=True)
        for tier,env,module in [(old,first,"Joint"),(trial,second,"Review")]:
            sp.run([sdk/"leanchecker","--fresh",module],cwd=tier,env=env,check=True)
        sp.run([sdk/"lean","-DwarningAsError=true",HERE/"Audit.lean"],cwd=trial,env=second,check=True)
        data.mkdir()
        fixtures(repo,data)
        witness=sp.check_output([sdk/"lean","-DwarningAsError=true","--run",HERE/"OfferCase.lean",
                                 data/"watch"],cwd=trial,env=second,text=True)
        assert 'Except.ok "proved fields=3, reads=44, registered=5"' in witness
        assert 'Except.error "original code 456 not licensed uniformly"' in witness
        editor=args.native.resolve()
        if editor.suffix==".zst":
            assert digest(editor.read_bytes())=="d48b2fe7ffef0b798f0f6c069836e0a297e2259b507272c433bf77b704d84899"
            sp.run(["zstd","-dq",editor,"-o",root/"patchelf"],check=True)
            editor=root/"patchelf"
            editor.chmod(0o700)
        result=experiment(editor,data)
        for name,row in result.items():
            for mode in ("legacy","registered"):
                out=data/(name+"."+mode)
                case=sp.run([sdk/"lean","-DwarningAsError=true","--run",HERE/"Callback.lean",mode,data/name,out],
                            cwd=trial,env=second,capture_output=True,text=True)
                assert (case.returncode==0)==out.exists()
                if out.exists():
                    loader(out)
                row[mode]=dict(output=digest(out.read_bytes()) if out.exists() else None,terminal=case.stdout+case.stderr)
        assert result==json.loads((HERE/"observed.json").read_bytes())
        for tier,env,filename,inputs in [(old,first,"Case",["split","both","none","watch"]),
            (trial,second,"Case",["split","both","none","watch"]),
            (trial,second,"Objects",["watch","watch.add","watch.replace","watch.registered","strict","strict.replace"])]:
            lines=sp.check_output([sdk/"lean","-DwarningAsError=true","--run",HERE/(filename+".lean"),
                                 *(data/name for name in inputs)],cwd=tier,env=env,text=True)
            assert lines==(HERE/("readback-"+("objects" if filename=="Objects" else tier.name)+".log")).read_text()
        emitted=[name+"."+op for name,row in result.items() for op in ("add","replace") if row[op]["exit"]==0]
        emitted.append("watch.registered")
        reads=sp.check_output([sdk/"lean","-DwarningAsError=true","--run",HERE/"Case.lean",
                               *(data/name for name in emitted)],cwd=old,env=first,text=True)
        assert reads==(HERE/"readback-emitted.log").read_text()
        print("All bound choices, kernels, ordinary outputs, refusal sentinels and provider checks passed.")

if __name__=="__main__":
    main()
