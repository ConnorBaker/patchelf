"""Replay the two original row orders against the registered bytes and package."""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import sys
import tempfile

HERE=Path(__file__).resolve().parent
h=runpy.run_path(str(HERE/"replay.py"))


def replay(work, prefix, joint, guarded=False):
    assert h["sha"](prefix)=="62736895717db4165670723ef1642b2f50f8dba8e1a7c3d04be398895ef70298"
    package=h["compare"](work,{"selected":h["reference"](work),"prefix":prefix,"joint":joint},guarded=guarded)
    cost=h["h"]["cost"](joint)
    for case in package["cases"].values():
        assert case["commands"]["prefix"]==case["commands"]["joint"]
    result={"source":{p:h["sha"](HERE/p) for p in ("joint-prefix.patch","needed-phase.patch")},"baseline":h["sha"](prefix),
            "native":{k:cost[k] for k in ("sha256","lines","source_bytes")},
            "admitted_sources":{k:c["original"] for k,c in package["cases"].items()},
            "joint_readers":package["joint_subscribers"]}
    if guarded:
        result["source"]=h["sha"](HERE/"joint-prefix.patch")
    else:
        result["paired_readers"]=package["paired_subscribers"]
    return result


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--guarded",action="store_true",help="replay the earlier query-dependent refusal")
    parser.add_argument("binaries",nargs="*",type=Path,help="existing single-row and joint natives")
    args=parser.parse_args()
    if len(args.binaries) not in (0,2): parser.error("provide both natives or neither")
    with tempfile.TemporaryDirectory(prefix="patchelf-joint-prefix-") as temp:
        work=Path(temp)
        if args.binaries:
            prefix,joint=(file.resolve(strict=True) for file in args.binaries)
        else:
            _,joint=h["build"](work,audit=False)
            prefix=work/"prefix"
            shutil.copy2(joint,prefix)
            editor=work/"editor"
            patches=["joint-prefix.patch"] if args.guarded else ["joint-prefix.patch","needed-phase.patch"]
            for patch in patches:
                h["run"]("patch","-s","-p1","-i",HERE/patch,cwd=editor)
            env=os.environ | {"PATH":str(h["src"]["h"]["SDK"])+":"+os.environ["PATH"]}
            h["run"]("lake","build","patchelf",cwd=editor,env=env)
            h["run"](sys.executable,"-B",h["meaning"]/"audit.py",editor)
        print(json.dumps(replay(work,prefix,joint,args.guarded),indent=2))
