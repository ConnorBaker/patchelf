"""Apply the path setter to the occurrence eraser's actual output on two producers."""
import argparse
import os
from pathlib import Path
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PACKAGE = runpy.run_path(str(HERE/"package-observation.py"))
run = PACKAGE["run"]


def modules(scratch):
    base = run("lake","--dir",ROOT/"theory","env","printenv","LEAN_PATH").decode().strip()
    batteries = ROOT/"editor/proofs/.lake/packages/batteries/.lake/build/lib/lean"
    env = dict(os.environ,LEAN_PATH=os.pathsep.join([str(scratch),str(batteries),base]))
    inputs = [HERE/(m+".lean") for m in ["NoteProjection","OccurrenceErase","ResidualPlan","CarrierHeader","ResidualFile","ResidualPath","LoadRoster","PathPublication","PathTransport"]]
    inputs += [ROOT/"research/denotation/tests/StableRoles.lean",
               ROOT/"research/compact-editor/bounded-spelling-roots/OriginalFittingSource.lean",
               ROOT/"research/compact-editor/bounded-spelling-roots/OriginalFitting.lean"]
    for f in inputs:
        subprocess.run(["lean","--root="+str(f.parent),"-o",scratch/(f.stem+".olean"),f],env=env,check=True)
    subprocess.run(["leanchecker","--fresh","PathTransport"],env=env,check=True)
    return env


def exercise(d,tool,lib,env,selected):
    d.mkdir()
    receipt = PACKAGE["compare"](d,tool,tool,lib)
    src = d/"edited.so"
    before = src.read_bytes()
    provider = receipt["version"].encode()
    assert run(d/"call",src).split() == [provider,os.fsencode(lib)]
    def evaluate(keep=None):
        e = dict(env,ELF_RESIDUAL_PATH=str(d))
        e.pop("ELF_PATH_KEEP",None)
        e.pop("ELF_PATH_INPUT",None)
        if keep is not None: e["ELF_PATH_KEEP"] = str(keep)
        return subprocess.run(["lean",HERE/"ResidualPathCheck.lean"],env=e,capture_output=True,text=True)

    probe = evaluate()
    assert probe.returncode == 0 and "original fitting certificate true" in probe.stdout,probe
    out = d/"relocated.so"
    saved = out.read_bytes()
    ordinary = d/"ordinary.so"
    run(selected,"--set-rpath","$ORIGIN/z","--output",ordinary,d/"path-erased.so")
    assert ordinary.read_bytes() == saved
    sections = PACKAGE["sections"](before)[2]
    [dynamic] = [s for s in sections if s[1] == 6]
    dyn = sections[dynamic[6]]
    pool = before[dyn[4]:dyn[4]+dyn[5]]
    path = os.fsencode(lib.parent)
    start = dyn[4]+pool.index(path+b"\0")
    assert before[start] != saved[start] and saved[start+len(path)] == before[start+len(path)] == 0
    out.write_bytes(b"previous destination")
    denied=evaluate(start)
    assert denied.returncode != 0 and "subscriber veto at second stage" in (denied.stderr+denied.stdout),denied
    assert out.read_bytes()==b"previous destination" and src.read_bytes()==before
    positive=evaluate(start+len(path))
    assert positive.returncode==0 and out.read_bytes()==saved,positive

    relocate(d,out,tool,lib,provider,bytes.fromhex(receipt["build_id"]))
    print(tool.name,"original certificate, residual notes, moved",provider.decode(),"second-stage byte veto",start,"NUL admitted",flush=True)


def relocate(d,out,tool,lib,provider,build_id):
    place=d/"prefix"
    (place/"z").mkdir(parents=True)
    shutil.copy2(lib,place/"z/libz.so.1")
    shutil.copy2(out,place/"relocated.so")
    for helper in ["call","observe"]:
        (place/helper).symlink_to(d/helper)
    moved=d/"moved"
    place.rename(moved)
    relocated=moved/"relocated.so"
    assert run(tool,"--print-rpath",relocated)==b"$ORIGIN/z\n"
    if build_id is None:
        assert PACKAGE["named"](relocated,PACKAGE["CACHE"]) is None
        assert PACKAGE["named"](relocated,PACKAGE["BUILD_ID"]) is None
        assert not any(line.startswith(b"segment 4 ") for line in run(d/"observe",relocated).splitlines())
        assert run(d/"call",relocated,"declared").strip() == b"42"
    else:
        assert PACKAGE["observe"](relocated,moved/"z/libz.so.1",provider) == (None,[],build_id)
    assert subprocess.check_output([d/"call",relocated],cwd="/",env={}).split() == [provider,os.fsencode(moved/"z/libz.so.1")]
    (moved/"z").rename(moved/"withdrawn")
    fallback=subprocess.run([d/"call",relocated],env={},cwd="/",capture_output=True)
    assert fallback.returncode!=0 or fallback.stdout.split()[1] != os.fsencode(moved/"z/libz.so.1")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pinned",type=Path)
    parser.add_argument("selected",type=Path)
    parser.add_argument("--zlib",type=Path,default=PACKAGE["fixture"]["NIX"]/"libz.so.1")
    args=parser.parse_args()
    with TemporaryDirectory(prefix="elf-path-residual-") as directory:
        tmp=Path(directory)
        env=modules(tmp)
        for i,tool in enumerate([args.pinned,args.selected]):
            exercise(tmp/str(i),tool.resolve(),args.zlib.absolute(),env,args.selected.resolve())
