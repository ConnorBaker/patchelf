"""Build the two-row command from the selected editor and replay its publication and size checks."""
import argparse
import gzip
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
probe = runpy.run_path(str(HERE/"compare.py"))
prior = probe["prior"]
p = prior["p"]
ROOT = p["src"]["ROOT"]
ENV = prior["k"]["d"]["ENV"]
BASE = "5d147ccf3513c13fc20c78b6f4af2b4c7f166661"
CURRENT = "16806d984f9efa94d8576056d8e0d4a2217e96a4c861713182c55891644505b8"
RELEASE = "6d44a4884820132daff20cdde1b2fe2c67951884a3ce9f557ade465aef28e933"
LEGACY = "9c24dad4460bc84b9ec8cdb5c360b4f519ab03622c6ebbd5460c42baca8f02fe"


def run(args, cwd, env=ENV):
    subprocess.run(args,cwd=cwd,env=env,check=True,stdout=sys.stderr)


def selected_source(work):
    data = subprocess.check_output(["git","-C",ROOT,"archive",BASE,"editor"])
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        archive.extractall(work,filter="data")
    return work/"editor"


def prepare(editor):
    packages=editor/"proofs/.lake/packages"
    packages.mkdir(parents=True,exist_ok=True)
    batteries=packages/"batteries"
    run(["git","clone","--quiet","--local","--no-checkout",ROOT/"editor/proofs/.lake/packages/batteries",batteries],editor)
    run(["git","checkout","--quiet","4af7237d146261353907b06a01b6f3fc06cfa067"],batteries)
    run(["git","remote","set-url","origin","https://github.com/leanprover-community/batteries"],batteries)


def verify(work,editor):
    graph=work/"proof"
    graph.mkdir()
    previous=HERE.parent/"shared/joint-source"
    for path in [HERE/"Source.lean", HERE/"Inclusion.lean",p["HERE"].parent/"meaning/JointWords.lean"]:
        shutil.copyfile(path,graph/path.name)
    public=graph/"JointPublic.lean"
    shutil.copyfile(previous/"JointPublic.lean",public)
    run(["patch","-s",public,"-i",previous/"direct-public.patch"],graph)
    public.rename(graph/"DirectPublic.lean")
    env=ENV|{"LEAN_PATH":os.pathsep.join(map(str,[graph,editor/".lake/build/lib/lean",
        editor/"proofs/.lake/build/lib/lean",editor/"proofs/.lake/packages/batteries/.lake/build/lib/lean"]))}
    (graph/"Verified.lean").write_text("import Inclusion\nimport DirectPublic\n")
    for mod in ["JointWords","Source","Inclusion","DirectPublic","Verified"]:
        run(["lean","-o",mod+".olean",mod+".lean"],graph,env)
    run(["leanchecker","--fresh","Verified"],graph,env)
    return graph


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("--selected",type=Path)
    parser.add_argument("--legacy",type=Path)
    args=parser.parse_args()
    with TemporaryDirectory(prefix="patchelf-compound-release-") as temp:
        work=Path(temp)
        selected=args.selected or ROOT/"editor/.lake/build/bin/patchelf"
        if not selected.exists() or p["sha"](selected)!=RELEASE:
            src=work/"selected"
            src.mkdir()
            selected_editor=selected_source(src)
            run(["lake","build","patchelf"],selected_editor)
            selected=selected_editor/".lake/build/bin/patchelf"
        assert p["sha"](selected)==RELEASE
        if args.legacy: legacy=args.legacy.resolve(strict=True)
        else:
            old=work/"legacy"
            old.mkdir()
            _,legacy=prior["binaries"](old)
        assert p["sha"](legacy)==LEGACY
        editor=selected_source(work)
        for patch in ["direct.patch","registered.patch"]:
            run(["patch","-s","-p1","-i",HERE/patch],work)
        prepare(editor)
        run(["lake","build","patchelf"],editor)
        run(["sh","proofs/check"],editor)
        exe=editor/".lake/build/bin/patchelf"
        assert p["sha"](exe)==CURRENT
        proof=verify(work,editor)
        cases=work/"cases"
        cases.mkdir()
        data=probe["compare"](cases,{"selected":selected,"candidate":exe,"legacy":legacy},proof)
        args.output.write_bytes(gzip.compress((json.dumps(data,sort_keys=True,indent=2)+"\n").encode(),mtime=0))


if __name__=="__main__":
    main()
