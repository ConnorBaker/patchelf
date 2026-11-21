"""Check the source contract against the candidate's built Lake modules."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ORDINARY = HERE.parents[1]
COMMAND = ORDINARY / "command"
CANDIDATE = "0739ebec9"
SDK_COMMIT = "f72c35b3f637c8c6571d353742168ab66cc22c00"
CLI_REV = "7802da01"
BASH = "7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519"
OUTPUT = "dca3b4cc230c49e5d4554878ae26955794772363e3dc6507ec4eae79af65b7fc"

def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()

def frozen(p):
    return json.loads(gzip.decompress(p.read_bytes()))

def file(module):
    return Path(*module.split(".")).with_suffix(".lean")

def run(work, args, *, candidate=CANDIDATE, native_ledger=None):
    sdk, product = args.sdk.resolve(), args.product.resolve()
    cli = product / ".lake/packages/Cli"
    prefixes = [work, cli / ".lake/build/lib/lean", product / ".lake/build/lib/lean"]
    env = os.environ | {"LEAN_PATH":os.pathsep.join(map(str,prefixes)),
                        "PATH":str(sdk)+os.pathsep+os.environ["PATH"]}
    def out(*cmd):
        return subprocess.check_output(cmd,cwd=work,env=env,stderr=subprocess.STDOUT,text=True).strip()
    assert SDK_COMMIT in out(sdk/"lean","--version")
    rev=out("git","-C",product,"rev-parse","HEAD")
    assert rev.startswith(candidate)
    assert out("git","-C",cli,"rev-parse","HEAD").startswith(CLI_REV)
    records=frozen(COMMAND/"sources.json.gz")
    nobits=ORDINARY/"validity/nobits"
    corrected=frozen(nobits/"rebuild.json.gz")["sources"]
    baseline=frozen(COMMAND/"final-replay.json.gz")["bindings"]
    native_file=native_ledger or HERE.parent/"pool-move-candidate/counterexample-0739/main.json.gz"
    native=frozen(native_file)["modules"] | frozen(HERE/"additional-product.json.gz")
    graph={n:r["direct"] for n,r in records.items()}
    paths={}
    for n,r in records.items():
        rel=file(n)
        if r["from"]=="product":
            f=product/rel
            expected=subprocess.check_output(["git","-C",product,"show",rev+":lean/"+str(rel)])
            assert f.read_bytes()==expected,(n,"candidate workspace differs from revision")
        elif r["from"]=="cli":
            f=cli/rel
            assert digest(f)==r["sha256"],n
        else:
            f=work/rel
            if r["from"]=="here":
                data=(COMMAND/rel).read_bytes()
            else:
                data=r["text"].encode()
            assert hashlib.sha256(data).hexdigest()==r["sha256"],n
            f.parent.mkdir(exist_ok=True,parents=True)
            f.write_bytes(data)
        paths[n]=f
    out("patch","-p1","--batch","-i",nobits/"reader-support.patch")
    bindings={}
    owned=[n for n,r in records.items() if r["from"] in {"here","research"}]
    for n in owned:
        assert digest(paths[n])==corrected[n],n
    out("patch","-p1","--batch","-i",HERE/"construction-source.patch")
    def build(n):
        f=paths[n]
        rel=file(n)
        prefix=(prefixes[1] if records[n]["from"]=="cli" else prefixes[2]) if n not in owned else work
        deps={}
        for d in map(Path,out(sdk/"lean","--deps",f).splitlines()):
            parent=next((p for p in prefixes if d.is_relative_to(p)),None)
            if parent:
                child=".".join(d.relative_to(parent).with_suffix("").parts)
                deps[child]=digest(d)
            else:
                assert d.resolve().is_relative_to(sdk.parent/"lib/lean"),d
        assert deps=={m:bindings[m]["facets"][".olean"] for m in graph[n]},n
        if n in owned:
            msg=out(sdk/"lean","--root="+str(work),"-DwarningAsError=true","-o",f.with_suffix(".olean"),f)
            assert "warning:" not in msg
        leaf=prefix/rel
        facets={s:digest(leaf.with_suffix(s)) for s in [".olean",".olean.private",".olean.server",".ir"]
                if leaf.with_suffix(s).is_file()}
        assert ".olean" in facets
        if n not in owned:
            source=native[n]
            assert digest(f)==source["sourceSHA"] and facets==source["facets"],n
            assert set(source["direct"])==set(deps),n
        return n,dict(source=digest(f),facets=facets,direct=deps)
    g=TopologicalSorter(graph);g.prepare()
    with ThreadPoolExecutor(max_workers=6) as pool:
        while g.is_active():
            ready=g.get_ready()
            for n,data in pool.map(build, ready):
                bindings[n]=data
                g.done(n)
    for leaf in ["OriginalFamily","VerifyCommand"]:
        out(sdk/"leanchecker",leaf)
    audit=work/"Audit.lean"
    audit.write_text('import OriginalFamily\nimport VerifyCommand\nimport Lean\nopen Lean Elab Command\nrun_cmd do\n'
        +'  let owners : List String := '+json.dumps(owned)+'\n  let env ← getEnv\n  let mut count := 0\n'
        +'  for (decl,_) in env.constants.toList do\n    let some idx := env.getModuleIdxFor? decl | continue\n'
        +'    if owners.contains env.header.moduleNames[idx.toNat]!.toString then\n      let ax ← collectAxioms decl\n'
        +'      if ax.any (fun n => ![`propext,`Quot.sound,`Classical.choice].contains n) then throwError "unexpected {decl} {ax}"\n'
        +'      count := count+1\n  logInfo m!"audited {count} declarations"\n')
    audited=out(sdk/"lean","-DwarningAsError=true",audit)
    src=args.bash.resolve()
    assert digest(src)==BASH
    dest=work/"bash-out"
    actual=out(sdk/"lean","--run",paths["VerifyCommand"],src,"$ORIGIN/../lib",dest)
    assert digest(src)==BASH and digest(dest)==OUTPUT
    return dict(product=rev,version=out(sdk/"lean","--version"),bindings=bindings,
             research_fresh=len(owned),old_interface_differences=sum(bindings[n]["facets"][".olean"]!=baseline[n]["facets"][".olean"]
                    for n in records if n not in owned),edges=sum(map(len,graph.values())),
             physical=sum(len(f.read_bytes().splitlines()) for f in paths.values()),modules=len(graph),
             identifiers=audited,kernels=["OriginalFamily","VerifyCommand"],bash=actual,output=OUTPUT)
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for f in ["sdk","product","bash","report"]: p.add_argument("--"+f,required=True,type=Path)
    a=p.parse_args()
    try:
        with tempfile.TemporaryDirectory(prefix="ordinary-fallback-proof-") as tmp:
            result=run(Path(tmp),a)
        a.report.write_bytes(gzip.compress(json.dumps(result,sort_keys=True).encode(),mtime=0))
        print({k:v for k,v in result.items() if k!="bindings"})
    except subprocess.CalledProcessError as e:
        print(e.stdout or "",flush=True)
        raise
