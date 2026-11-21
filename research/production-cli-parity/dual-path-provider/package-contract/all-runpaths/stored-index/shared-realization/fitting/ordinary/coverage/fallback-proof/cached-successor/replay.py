"""Rebind the eight ordinary FORCE clients affected by the 779 cache-guarded successor."""
import argparse
import gzip
import json
from graphlib import TopologicalSorter
from pathlib import Path
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CANDIDATE = "779d9fe0b"

def main(*, candidate=CANDIDATE, parent=HERE.parent/"bindings.json.gz",
         ledger=HERE.parents[1]/"pool-move-candidate/main.json.gz", native_bash=False):
    parser = argparse.ArgumentParser(description=__doc__)
    for f in ["sdk","product","bash","report"]:
        parser.add_argument("--"+f,required=True,type=Path)
    parser.add_argument("--native-ledger",type=Path,default=ledger)
    args=parser.parse_args()
    previous=runpy.run_path(str(HERE.parent/"replay.py"))
    old=previous["frozen"](parent)
    native=previous["frozen"](args.native_ledger)
    assert native["source"].startswith(candidate)
    with tempfile.TemporaryDirectory(prefix="ordinary-cache-fallback-") as tmp:
        work=Path(tmp)
        result=previous["run"](work,args,candidate=candidate,native_ledger=args.native_ledger)
        if native_bash:
            binary=args.product.resolve()/".lake/build/bin/patchelf"
            assert previous["digest"](binary)==native["native"]
            source=args.bash.resolve()
            destination=work/"native-out"
            subprocess.run([binary,"--force-rpath","--set-rpath","$ORIGIN/../lib",
                            "--output",destination,source],check=True)
            assert destination.read_bytes()==(work/"bash-out").read_bytes()
            assert previous["digest"](source)==previous["BASH"]
            result["nativeBash"]={"binary":native["native"],"source":previous["BASH"],
                                  "output":previous["digest"](destination),"size":destination.stat().st_size}
        result["flagFileInterfaceBytes"]=(work/"FittedFile.olean").stat().st_size
    graph=old["bindings"]
    affected={"Patchelf.CLI.Flags"}
    for n in TopologicalSorter({n:r["direct"] for n,r in graph.items()}).static_order():
        if affected.intersection(graph[n]["direct"]):
            affected.add(n)
    assert len(affected)==9
    assert graph.keys()==result["bindings"].keys()
    for n,now in result["bindings"].items():
        before=graph[n]
        assert now["direct"].keys()==before["direct"].keys(),n
        if n not in affected:
            assert now==before,n
        else:
            assert (now["source"]!=before["source"])==(n=="Patchelf.CLI.Flags"),n
    result["parent"]=old["product"]
    result["sourceReverseClosure"]=sorted(affected)
    result["unchangedOutsideReverseClosure"]=len(graph)-len(affected)
    result["matchingCompleteRecords"]=sum(graph[n]==now for n,now in result["bindings"].items())
    result["changedOlean"]=sorted(n for n,now in result["bindings"].items()
           if graph[n]["facets"][".olean"]!=now["facets"][".olean"])
    result["researchReconstructedWithParentBindings"]=104
    result["nativeLedgerSHA256"]=previous["digest"](args.native_ledger)
    result["priorProofLedgerSHA256"]=previous["digest"](parent)
    args.report.write_bytes(gzip.compress(json.dumps(result,sort_keys=True).encode(),mtime=0))
    print(json.dumps({k:v for k,v in result.items() if k!="bindings"},indent=2))

if __name__=="__main__":
    main()
