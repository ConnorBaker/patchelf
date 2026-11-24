"""Replay one of five actual Query implementations on a clean archive of the release."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import package

HERE = Path(__file__).resolve().parent
PUB = HERE.parent
ROOT = HERE.parents[6]
RELEASE = "dddfd3e8ff7a36963247fffe8920ee9b97792136"
NATIVES = {
    "selected": "a6708e5387e4040dd034ac4eded25a188ef666ab1f521330b5ebb0cfc69aad19",
    "coarse": "9392527506f47d77999e42b89fc20dc099d84d502be3bd684db78fad9d26eb94",
    "fixed": "2d91ffa7958348a143ca5c145f4570586878b00de3584f278c7b7a5bf410efbc",
    "demand": "6e1ed99b38031764d8ea35d2545f518151ac10ca8f8d9ccaf7c7285e00f3a4dd",
    "ordered": "9a74fb8b52dbb783b494a51681d6d1da08a76f60fce6cb95ab6faf3660d24212",
    "decoded": "9a74fb8b52dbb783b494a51681d6d1da08a76f60fce6cb95ab6faf3660d24212",
    "projected": "f5b87beaf05e972a2f024d04876b3b2d84d19b77d3a359e43c223119dbf2f7a8",
}

def run(*args, **kw):
    return subprocess.run(args, check=True, **kw)

def verify(path, key):
    assert hashlib.sha256(path.read_bytes()).hexdigest() == NATIVES[key], (key,path)

def replay(work, args):
    editor = work/"editor"
    editor.mkdir()
    archive = run("git","-C",ROOT,"archive",RELEASE+":editor",capture_output=True).stdout
    run("tar","-x","-C",editor,input=archive)
    native = editor/".lake/build/bin/patchelf"
    selected = args.selected or work/"selected"
    if not args.selected:
        run("lake","build","patchelf",cwd=editor)
        shutil.copyfile(native, selected)
        selected.chmod(0o755)
    verify(selected,"selected")
    for n in ("Local","LocalComplete","Projected","Token","TokenArea","Inspect"):
        shutil.copyfile(HERE/(n+".lean"),work/(n+".lean"))
    for n in ("Winner","Public","Source","Roster","Complete"):
        shutil.copyfile(PUB/(n+".lean"),work/(n+".lean"))
    run("patch","--fuzz=0","-s","Public.lean",PUB/"posix.patch",cwd=work)
    run("patch","--fuzz=0","-s","-o","Reader.lean",PUB.parent/"DirectFrame.lean",PUB/"image.patch",cwd=work)
    shutil.copyfile(PUB.parents[2]/"no-clobber/owner-move/source-proof/Frame.lean",work/"Frame.lean")
    def apply(where, filename):
        run("patch","--fuzz=0","-p1","-s","-i",HERE/filename,cwd=where)
    apply(work,"reader.patch")
    apply(editor,"demand.patch")
    if args.variant in ("projected","decoded","ordered"):
        apply(work,"projected.patch")
        if args.variant in ("decoded","ordered"):
            apply(work,"decoded.patch")
            if args.variant == "ordered":
                apply(work,"ordered.patch")
                shutil.copyfile(PUB/"object-frame/marker/View.lean",work/"View.lean")
                shutil.copyfile(HERE/"InspectOrder.lean",work/"InspectOrder.lean")
    elif args.variant != "demand":
        apply(editor,args.variant+".patch")
    run("lake","build","patchelf",cwd=editor)
    verify(native,args.variant)
    run(editor/"proofs/check",cwd=editor)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[work,editor/".lake/build/lib/lean",
        editor/"proofs/.lake/build/lib/lean",editor/"proofs/.lake/packages/batteries/.lake/build/lib/lean"])))
    modules = ["Frame","Token","TokenArea"] + (["View"] if args.variant == "ordered" else []) + (["Projected"] if args.variant in ("projected","decoded","ordered") else [])
    for n in modules+["Local","Reader","Winner","Source","Public","Roster","Complete","LocalComplete"]:
        run("lean","-j1","-DwarningAsError=true","-DmaxHeartbeats=1500000","-o",n+".olean",n+".lean",cwd=work,env=env)
    (work/"QueryAudit.lean").write_text("import LocalComplete\nimport Reader\nimport TokenArea\n#print axioms Fit.completeFrom\n#print axioms DirectAcquisition.fittingRead\n#print axioms Fit.Token.area_iff\n")
    run("lean","-o","QueryAudit.olean","QueryAudit.lean",cwd=work,env=env)
    run("leanchecker","--fresh","QueryAudit",cwd=work,env=env)
    def probe(arguments):
        return run("lean","--run","Inspect.lean",*arguments,cwd=work,env=env,capture_output=True,text=True).stdout.strip()
    package.exercise(work, selected, native, probe, args.variant)
    if args.variant == "ordered":
        gold = work/"gold.so"
        run("cc","-x","c","-","-shared","-nostdlib","-fPIC","-fuse-ld=gold","-Wl,--build-id=none",
            "-o",gold,input=b"extern int provider(void); int current(void) { return provider(); }")
        data = gold.read_bytes()
        _, ss = package.fit.sections(data)
        strings = ss[".strtab"]
        index = data.index(b"_DYNAMIC\0",strings[4],strings[4]+strings[5])+7
        observation = run("lean","--run","InspectOrder.lean",gold,str(index),cwd=work,env=env,text=True,capture_output=True).stdout.strip()
        assert observation == "false,true,false,0,1,0,true", observation
        print("gold edit and reversal",observation)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("variant",choices=["coarse","fixed","demand","projected","decoded","ordered"])
    parser.add_argument("--selected",type=lambda p: Path(p).resolve(),help="reuse a digest-checked ordinary native")
    with tempfile.TemporaryDirectory(prefix="patchelf-locality-replay-") as stage:
        replay(Path(stage), parser.parse_args())
