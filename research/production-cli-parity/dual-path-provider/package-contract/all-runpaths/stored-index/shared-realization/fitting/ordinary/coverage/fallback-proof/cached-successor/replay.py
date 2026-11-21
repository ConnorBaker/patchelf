"""Rebind the eight ordinary FORCE clients affected by the 779 cache-guarded successor."""
import argparse
import gzip
import json
from graphlib import TopologicalSorter
from pathlib import Path
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
CANDIDATE = "779d9fe0b"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for f in ["sdk","product","bash","report"]:
        parser.add_argument("--"+f,required=True,type=Path)
    parser.add_argument("--native-ledger",type=Path,default=HERE.parents[1]/"pool-move-candidate/main.json.gz")
    args=parser.parse_args()
    previous=runpy.run_path(str(HERE.parent/"replay.py"))
    old=previous["frozen"](HERE.parent/"bindings.json.gz")
    native=previous["frozen"](args.native_ledger)
    assert native["source"].startswith(CANDIDATE)
    with tempfile.TemporaryDirectory(prefix="ordinary-cache-fallback-") as tmp:
        work=Path(tmp)
        result=previous["run"](work,args,candidate=CANDIDATE,native_ledger=args.native_ledger)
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
    result["priorProofLedgerSHA256"]=previous["digest"](HERE.parent/"bindings.json.gz")
    args.report.write_bytes(gzip.compress(json.dumps(result,sort_keys=True).encode(),mtime=0))
    print(json.dumps({k:v for k,v in result.items() if k!="bindings"},indent=2))

if __name__=="__main__":
    main()
