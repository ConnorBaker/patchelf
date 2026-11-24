"""Build the query interpreter and the same public fitting SET result."""
import argparse
import importlib.util
import os
from pathlib import Path
import shutil
import struct
import tempfile

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("source_case", HERE.parent/"replay.py")
source = importlib.util.module_from_spec(spec)
spec.loader.exec_module(source)
base, pkg, pub = source.base, source.pkg, source.PUB
query = pub/"query-locality"
NATIVE = "26aedc6a15c54f3d73ed51af1ffa1eb1db7e84c5ca577dd9c93fd9835583a70d"

def run(work, args):
    editor = work/"editor"
    editor.mkdir()
    base.run("tar","-x","-C",editor,input=base.git(base.ROOT,"archive",base.POSIX+":editor"))
    for patch in [query/"demand.patch",query/"numeric/operands.patch"]:
        base.run("patch","--fuzz=0","-s","-p1","-i",patch,cwd=editor)
    if args.product:
        for file in [*editor.rglob("*.lean"), editor/"Editor/output.cpp", editor/"lean-toolchain"]:
            assert file.read_bytes() == (args.product/file.relative_to(editor)).read_bytes(), file
        editor = args.product
    else:
        base.run("lake","build","patchelf",cwd=editor)
    tool = editor/".lake/build/bin/patchelf"
    assert base.digest(tool) == NATIVE
    env = dict(os.environ,LEAN_PATH=str(work)+":"+str(editor/".lake/build/lib/lean"))
    deps = ["Batteries/Lean/LawfulMonad","Batteries/Tactic/OpenPrivate"]
    for module in deps:
        target = work/(module+".lean")
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(base.git(args.batteries,"show",base.BATT+":"+module+".lean"))
    (work/"OneInput.lean").write_bytes(base.git(base.ROOT,"show",base.POSIX+":editor/proofs/OneInput.lean"))
    paths = [*(pub/(m+".lean") for m in ["Winner","Source","Public","Roster","Complete"]),
             pub.parents[2]/"no-clobber/owner-move/source-proof/Frame.lean",
             pub/"retirement/Retirement.lean",query/"Local.lean",query/"numeric/GeneralNumeric.lean",
             HERE.parent/"Slot.lean",pub/"Check.lean"]
    for f in paths:
        shutil.copyfile(f,work/f.name)
    base.run("patch","--fuzz=0","-s","Public.lean",pub/"posix.patch",cwd=work)
    base.run("patch","--fuzz=0","-s","Slot.lean",HERE/"slot.patch",cwd=work)
    assert base.digest(work/"Slot.lean") == "bf7955ecbf728250be7a5905be1df4bbbdd9fca0bfd4d48b3c5be9e05d57e104"
    base.run("patch","--fuzz=0","-s","Slot.lean",HERE/"suffix.patch",cwd=work)
    assert base.digest(work/"Slot.lean") == "0c1397503b61e7d4d8e66b33513a79b43f329b032809f81ba6e7de64c70b2f62"
    (work/"Endpoint.lean").write_text("import Slot\n#print axioms Fit.qualify\n")
    for m in [*deps,"OneInput",*(f.stem for f in paths),"Endpoint"]:
        base.run("lean","-j1","-DwarningAsError=true","-DmaxHeartbeats=1500000","-o",m+".olean",m+".lean",cwd=work,env=env)
    base.run("leanchecker","--fresh","Endpoint",cwd=work,env=env)
    base.exercise(work,editor,env,NATIVE)
    base.denied_write(tool,work/"moved/leading.so")
    source.controls(work,editor,env,NATIVE)
    variants = work/"lookalikes"
    variants.mkdir()
    fixtures = source.load("dynamic_lookalikes",query/"package.py")
    for label, request, original, expected, _ in fixtures.sources(variants):
        predicted, out = variants/"prediction.so", variants/"normal.so"
        assert source.probe(work,env,original,request,predicted) == "qualified"
        assert predicted.read_bytes() == expected
        shutil.copyfile(original,out)
        base.run(tool,"--set-rpath",request,out)
        assert out.read_bytes() == expected and pkg.guest(out) == (29,36)
        print(label,"certified",base.digest(out),flush=True)
    # Enroll the original path suffix after its eight private bytes.
    src = variants/"suffix.so"
    b = bytearray((variants/"bound.so").read_bytes())
    _, sections = pkg.sections(b)
    pool, sym = sections[".dynstr"], sections[".symtab"]
    pos = b.index(pkg.OLD.encode()+b"\0",pool[4],pool[4]+pool[5])
    struct.pack_into("<I",b,sym[4]+24,pos+8-pool[4])
    src.write_bytes(b)
    assert pkg.guest(src) == (17,36)
    predicted = variants/"partial-prediction.so"
    assert source.probe(work,env,src,"$ORIGIN",predicted) == "qualified"
    out = variants/"shared-suffix-out.so"
    base.run(tool,"--set-rpath","$ORIGIN","--output",out,src)
    assert out.read_bytes() == predicted.read_bytes() and pkg.guest(out) == (29,36)
    assert out.read_bytes()[pos+8:pos+len(pkg.OLD)+1] == b[pos+8:pos+len(pkg.OLD)+1]
    print("enrolled suffix certified",base.digest(src),base.digest(out),flush=True)
    stripped = work/"moved/stripped.so"
    base.run("strip","--strip-debug","-o",stripped,work/"moved/leading.so")
    predicted = work/"predicted-stripped.so"
    assert source.probe(work,env,stripped,pkg.NEW,predicted) == "qualified"
    assert pkg.guest(stripped) == (17,36)
    base.run(tool,"--set-rpath",pkg.NEW,stripped)
    assert stripped.read_bytes() == predicted.read_bytes() and pkg.guest(stripped) == (29,36)
    print("stripped certified",base.digest(stripped),flush=True)

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--product",type=lambda p:Path(p).resolve())
    parser.add_argument("--batteries",type=Path,default=Path.home()/"Packages/mathlib4/.lake/packages/batteries")
    with tempfile.TemporaryDirectory(prefix="patchelf-query-file-") as tmp:
        run(Path(tmp),parser.parse_args())
