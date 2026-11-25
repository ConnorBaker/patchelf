"""Build the measured joint alternatives, check the once-only file action and run its clients."""
import argparse
import gzip
import json
import os
from pathlib import Path
import runpy
import shutil
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
compare=runpy.run_path(str(HERE/"compare.py"))["compare"]
parent=runpy.run_path(str(HERE.parent/"replay.py"))
run=parent["run"]
sha=parent["p"]["sha"]


def build(work,patches):
    work.mkdir()
    editor=parent["selected_source"](work)
    for patch in patches: run(["patch","-s","-p1","-i",patch],work)
    run(["lake","build","patchelf"],editor)
    return editor/".lake/build/bin/patchelf"


def replay(work):
    selected=parent["ROOT"]/"editor/.lake/build/bin/patchelf"
    if not selected.exists() or sha(selected)!=parent["RELEASE"]: selected=build(work/"selected",[])
    patch=HERE.parent/"direct.patch"
    twice=build(work/"twice",[patch,HERE.parent/"registered.patch"])
    once=build(work/"once",[patch,HERE/"once.patch"])
    assert sha(selected)==parent["RELEASE"] and sha(twice)==parent["CURRENT"]
    assert sha(once)=="92a4207a478efcbf3cb7df282386df3548bd9c5b5eb4ce6abb382cf15178f9a6"
    editor=once.parents[3]
    parent["prepare"](editor)
    run(["sh","proofs/check"],editor)
    shutil.copyfile(HERE/"Entry.lean",work/"Entry.lean")
    env=parent["ENV"]|{"LEAN_PATH":os.pathsep.join(map(str,[work,editor/".lake/build/lib/lean",
        editor/"proofs/.lake/build/lib/lean",editor/"proofs/.lake/packages/batteries/.lake/build/lib/lean"]))}
    run(["lean","-o","Entry.olean","Entry.lean"],work,env)
    run(["leanchecker","--fresh","Entry"],work,env)
    package=work/"controls"
    package.mkdir()
    return compare(package,{"selected":selected,"twice":twice,"once":once})


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    args=ap.parse_args()
    with TemporaryDirectory(prefix="patchelf-once-replay-") as t:
        data=replay(Path(t))
        args.output.write_bytes(gzip.compress((json.dumps(data,sort_keys=True,indent=2)+"\n").encode(),mtime=0))
