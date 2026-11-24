"""Kernel-check the source-only SET constructor and compare with the actual POSIX file action."""
import argparse
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PUB = HERE.parent

def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

base = load("file_publication", PUB / "replay.py")
pkg = load("gnu_fit", PUB.parents[1] / "check.py")

def certify(work, editor, env):
    old = (PUB.parents[3]/"debug-source/scan-comparison/Equal.lean").read_text()
    (work/"Equal.lean").write_text(old.split("def oldScan")[0]+"end Editor.Dynamic\n")
    assert base.digest(work/"Equal.lean") == "226a0eb0533bd4812591ac59910fc120347de95d299e182ab2db386c193920a8"
    paths = [PUB/"object-frame/Objects.lean", PUB/"numeric/Numeric.lean",
             PUB/"numeric/NumericCertificate.lean", PUB/"retirement/Retirement.lean", HERE/"Slot.lean"]
    for p in paths:
        if p.name == "Objects.lean":
            (work/p.name).write_bytes(base.git(base.ROOT,"show","629434cd8:"+str(p.relative_to(base.ROOT))))
        else:
            shutil.copyfile(p, work/p.name)
    assert base.digest(work/"Objects.lean") == "cd37755b0f52bc222a1ef6f4c3610b6b9ff52c811c16d72377bae3acd3840885"
    for mod in ["Equal", *(p.stem for p in paths)]:
        base.run("lean","-j1","-DmaxHeartbeats=1500000","-DwarningAsError=true","-o",mod+".olean",mod+".lean",cwd=work,env=env)
    (work/"Endpoint.lean").write_text("import Slot\n#print axioms Fit.qualify\n")
    base.run("lean","-DwarningAsError=true","-o","Endpoint.olean","Endpoint.lean",cwd=work,env=env)
    base.run("leanchecker","--fresh","Endpoint",cwd=work,env=env)
    controls(work,editor,env,base.POSIX_NATIVE)

def probe(work, env, source, request, proposal):
    return base.run("lean","-j1",str(HERE/"Probe.lean"),cwd=work,capture_output=True,text=True,
        env=dict(env,FIT_ELF=str(source),FIT_PATH=request,FIT_RESULT=str(proposal))).stdout.strip()

def controls(work, editor, env, native):
    moved = work/"moved"
    tool = editor/".lake/build/bin/patchelf"
    assert base.digest(tool) == native
    first, neighbor = moved/"leading.so", moved/"directory.so"
    buf = bytearray(first.read_bytes())
    _, sections = pkg.sections(buf)
    note = sections[".comment"]
    offset = buf.index(b"GCC:", note[4], note[4]+note[5])
    buf[offset] = ord("H")
    mutable = moved/"comment.so"
    mutable.write_bytes(buf)
    for source, name, byte, expected in [(first,"new",36,True),(neighbor,"new",111,False),
                                         (neighbor,"other",111,True),(mutable,"new",36,True)]:
        request = "$ORIGIN/"+name
        proposal = work/"proposal.so"
        proposal.write_bytes(b"sentinel")
        outcome = probe(work,env,source,request,proposal)
        assert (outcome == "qualified") == expected, (source, outcome)
        assert expected or outcome == "refused original mapped reader observes a changed byte", outcome
        target = moved/"actual.so"
        shutil.copyfile(source,target)
        assert pkg.guest(target) == (17,byte)
        result = subprocess.run([tool,"--set-rpath",request,target],capture_output=True)
        assert (result.returncode,result.stdout,result.stderr) == (0,b"",b"")
        assert (target.read_bytes() == proposal.read_bytes()) == expected
        assert base.run(tool,"--print-rpath",target,capture_output=True).stdout == (request+"\n").encode()
        assert pkg.guest(target) == (29,byte)
        print(source.name,base.digest(source),name,outcome,base.digest(target),sep=" ",flush=True)
    load("renamed_section", HERE/"renamed.py").exercise(pkg,first,tool,lambda *args: probe(work,env,*args))
    load("changed_provider", HERE/"provider.py").exercise(pkg,first,tool,lambda *args: probe(work,env,*args))
    assert mutable.read_bytes()[offset] == (moved/"actual.so").read_bytes()[offset] == ord("H")

def main(work, args):
    args.posix = True
    base.main(work, args)
    editor = args.product or work/"editor"
    env = dict(os.environ,LEAN_PATH=str(work)+":"+str(editor/".lake/build/lib/lean"))
    certify(work,editor,env)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--product",type=lambda p: Path(p).resolve())
    parser.add_argument("--batteries",type=Path,default=Path.home()/"Packages/mathlib4/.lake/packages/batteries")
    with tempfile.TemporaryDirectory(prefix="patchelf-certified-file-") as stage:
        main(Path(stage),parser.parse_args())
