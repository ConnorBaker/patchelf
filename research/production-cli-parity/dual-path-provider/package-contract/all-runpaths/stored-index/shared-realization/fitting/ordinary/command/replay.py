"""Rebuild the ordinary FORCE theorem from its pinned executable and Lean research sources."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PRODUCT = "027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6"
BASH = "7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519"
OUTPUT = "dca3b4cc230c49e5d4554878ae26955794772363e3dc6507ec4eae79af65b7fc"

def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def read(path):
    return json.loads(gzip.decompress(path.read_bytes()))

def file_name(module):
    return Path(*module.split(".")).with_suffix(".lean")

def closure(records, roots):
    seen = set()
    def visit(name):
        if name not in seen:
            seen.add(name)
            for child in records[name]["direct"]:
                visit(child)
    for name in roots:
        visit(name)
    return seen

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sdk", type=Path, required=True, help="Lean 4.29.1 bin directory")
    ap.add_argument("--lower",type=Path,help="optional authenticated 027b lower prefix")
    ap.add_argument("--bash", type=Path, help="pinned installed AArch64 Bash to certify and publish")
    ap.add_argument("--controls",action="store_true",help="with --bash, check the tag, OS payload and trailer variants")
    ap.add_argument("--coverage",type=Path,help="run the ten preselected package controls and write results here")
    ap.add_argument("--report",type=Path)
    a=ap.parse_args()
    sdk=a.sdk.resolve()
    version=subprocess.check_output([sdk/"lean","--version"],text=True).strip()
    assert "version 4.29.1," in version,version
    assert not a.controls or a.bash,"--controls requires --bash"
    records=read(HERE/"sources.json.gz")
    original=read(HERE/"bindings.json.gz")
    pins=read(HERE.parent/"eligibility/product-bindings.json.gz")
    repo=Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],cwd=HERE,text=True).strip())
    with tempfile.TemporaryDirectory(prefix="ordinary-force-") as tmp:
        base=Path(tmp); work=base/"sources";work.mkdir()
        version_file=subprocess.check_output(["git","-C",repo,"show",PRODUCT+":version"])
        (base/"version").write_bytes(version_file)
        lower=a.lower.resolve() if a.lower else None
        if lower: assert (lower.parent/"version").read_bytes()==version_file
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,([work,lower] if lower else [work]))),
                 PATH=str(sdk)+os.pathsep+os.environ["PATH"])
        results={}
        def build(n):
            rec=records[n];rel=file_name(n)
            borrowed=lower and rec["from"] in {"product","cli"}
            root=lower if borrowed else work
            f=root/rel
            if borrowed:
                assert pins[n]["source"]==rec["sha256"]==digest(f)
                for ext,expected in pins[n]["facets"].items():
                    assert digest(f.with_suffix(ext))==expected,(n,ext)
            else:
                if rec["from"]=="product":
                    data=subprocess.check_output(["git","-C",repo,"show",PRODUCT+":lean/"+str(rel)])
                elif rec["from"]=="here":
                    data=(HERE/rel).read_bytes()
                else:
                    data=rec["text"].encode()
                assert hashlib.sha256(data).hexdigest()==rec["sha256"],n
                f.parent.mkdir(parents=True,exist_ok=True)
                f.write_bytes(data)
                compiled=subprocess.run([sdk/"lean","--root="+str(work),"-DwarningAsError=true",
                    "-o",f.with_suffix(".olean"),f],cwd=work,env=env,capture_output=True,text=True)
                if compiled.returncode:
                    raise RuntimeError(f"{n}\n{compiled.stdout}{compiled.stderr}")
            rows=f.read_bytes().splitlines()
            assert len(rows)==rec["physical"] and sum(bool(s.strip()) for s in rows)==rec["nonblank"]
            actual={}
            for d in map(Path,subprocess.check_output([sdk/"lean","--deps",f],env=env,cwd=work,text=True).splitlines()):
                parent=next((p for p in [work,lower] if p and d.is_relative_to(p)),None)
                if parent:
                    key=".".join(d.relative_to(parent).with_suffix("").parts)
                    actual[key]=digest(d)
                else: assert d.resolve().is_relative_to(sdk.parent/"lib/lean"),d
            assert sorted(actual)==rec["direct"]==sorted(original[n]["direct"]),n
            assert all(results[m]["facets"][".olean"]==v for m,v in actual.items()),n
            if borrowed: assert actual==pins[n]["direct"],n
            facets={e:digest(f.with_suffix(e)) for e in original[n]["facets"]}
            return n,{"direct":actual,"facets":facets}
        graph=TopologicalSorter({n:r["direct"] for n,r in records.items()});graph.prepare()
        with ThreadPoolExecutor(max_workers=6) as pool:
            while graph.is_active():
                names=graph.get_ready()
                for n,r in pool.map(build,names):
                    results[n]=r;graph.done(n)
        for leaf in ["OriginalFamily","VerifyCommand"]:
            subprocess.run([sdk/"leanchecker",leaf],env=env,cwd=work,check=True)
        # All declarations in the source-bound research union, including generated declarations.
        names=[n for n,r in records.items() if r["from"] in {"here","research"}]
        audit=work/"Audit.lean"
        audit.write_text('import OriginalFamily\nimport VerifyCommand\nimport Lean\nopen Lean Elab Command\n'
            +'run_cmd do\n  let owners : List String := '+json.dumps(names)+'\n'
            +'  let env ← getEnv\n  let mut count := 0\n  for (decl,_) in env.constants.toList do\n'
            +'    let some idx := env.getModuleIdxFor? decl | continue\n'
            +'    if owners.contains env.header.moduleNames[idx.toNat]!.toString then\n'
            +'      let ax ← collectAxioms decl\n      if ax.any (fun n => ![`propext,`Quot.sound,`Classical.choice].contains n) then\n'
            +'        throwError "unexpected axiom {decl} {ax}"\n      count := count+1\n  logInfo m!"audited {count} declarations"\n')
        audited=subprocess.check_output([sdk/"lean","-DwarningAsError=true",audit],env=env,cwd=work,text=True).strip()
        checks={}
        if a.bash:
            original_file=a.bash.resolve()
            assert digest(original_file)==BASH
            dest=base/"out"
            subprocess.run([sdk/"lean","--run",work/"VerifyCommand.lean",original_file,"$ORIGIN/../lib",dest],
                env=env,cwd=work,check=True)
            assert digest(dest)==OUTPUT and digest(original_file)==BASH
            checks={"bash":BASH,"output":OUTPUT,"size":dest.stat().st_size}
            if a.controls:
                fixture=runpy.run_path(str(HERE.parent/"public-review/replay.py"))["fixture"]
                original=original_file.read_bytes()
                rpath=bytearray(original)
                struct.pack_into("<Q",rpath,1043128,15)
                inputs={"bash":original,"orig-rpath":bytes(rpath),"changed-tag":fixture(original,1,0)[0],
                    "high-tag":fixture(original,1,1)[0],"empty-past-eof":fixture(original,0,1)[0],"trailer":original+b"Z"}
                for row in json.loads((HERE/"cases.json").read_text()):
                    case=row["case"]
                    src=base/(case+".source");src.write_bytes(inputs[case])
                    dest=base/(case+".result");dest.write_bytes(b"expected unchanged on certificate refusal")
                    assert digest(src)==row["source"] and digest(dest)==row["destination_before"]
                    run=subprocess.run([sdk/"lean","--run",work/"VerifyCommand.lean",src,"$ORIGIN/../lib",dest],
                        cwd=work,env=env,text=True,capture_output=True)
                    assert (run.returncode,run.stdout.strip(),run.stderr.strip())==(row["status"],row["stdout"],row["stderr"]),case
                    assert digest(src)==row["source"] and digest(dest)==row["destination_after"],case
                checks["controls"]=list(inputs)
        costs={}
        for name,roots in [("source theorem",["OriginalFamily"]),("certifier",["CertifiedFile"]),
                           ("file runner",["VerifyCommand"]),("union",["OriginalFamily","VerifyCommand"])]:
            group=closure(records,roots)
            costs[name]={"modules":len(group),"physical":sum(records[n]["physical"] for n in group),
                         "nonblank":sum(records[n]["nonblank"] for n in group),
                         "edges":sum(len(records[n]["direct"]) for n in group)}
        report={"version":version,"product":PRODUCT,"cost":costs,"audit":audited,"checks":checks,
                "fresh":sum(not (lower and r["from"] in {"product","cli"}) for r in records.values()),
                "bindings":results}
        if a.report:
            a.report.write_bytes(gzip.compress(json.dumps(report,sort_keys=True).encode(),mtime=0))
        if a.coverage:
            coverage=HERE.parent/"coverage/full-source/run.py"
            subprocess.run([sys.executable,"-B",coverage,"--sdk",sdk,"--upper",work,"--lower",lower or work,
                            "--output",a.coverage.resolve()],check=True)
        print(json.dumps({k:v for k,v in report.items() if k!="bindings"},indent=2))
if __name__=="__main__":
    main()
