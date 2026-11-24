"""Replace the ordinary name-assignment choice on the same public ELF."""
import hashlib
import importlib.util
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PUB = HERE.parents[2]
spec=importlib.util.spec_from_file_location("source_base",PUB/"replay.py")
base=importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)
spec=importlib.util.spec_from_file_location("fit_input",PUB.parents[1]/"check.py")
pkg=importlib.util.module_from_spec(spec)
spec.loader.exec_module(pkg)

def check(tools,work):
    pkg.providers(work)
    old=work/"source.so"
    pkg.build(work,old,0,False,True)
    _,va,*_=pkg.facts(old.read_bytes())
    def row(b):
        _,sections=pkg.sections(b)
        pos,n=sections[".dynamic"][4:6]
        data=dict(struct.iter_unpack("<QQ",b[pos:pos+n]))
        return (data[29],data[5],data[10])
    for delta,request in [(0,b"$ORIGIN/new"),(8,b"$ORIGIN/new"),(0,b"$ORIGIN/\xff")]:
        if request.endswith(b"\xff"):
            p=os.fsencode(work)+b"/\xff"
            os.mkdir(p)
            shutil.copyfile(work/"new/libfit.so",p+b"/libfit.so")
        pkg.build(work,old,va+delta,False,True)
        assert pkg.guest(old)==(17,111 if delta else 36) and row(old.read_bytes())==(37,536,68)
        reference=None
        for policy,tool in tools:
            outcomes=[]
            for print_old in (False,True):
                out=work/"out.so"
                out.write_bytes(b"sentinel")
                r=subprocess.run([tool,*(["--print-rpath"] if print_old else []),"--set-rpath",request,
                                  "--output",out,old],capture_output=True)
                assert r.stdout==((pkg.OLD+"\n").encode() if print_old else b"")
                data=out.read_bytes()
                if policy=="unguarded" and delta:
                    assert r.returncode==1 and b"does not realize requested live names" in r.stderr and data==b"sentinel"
                else:
                    assert (r.returncode,r.stderr)==(0,b"") and pkg.guest(out)==(29,111 if delta else 36)
                    assert row(data)==((68,796,80) if delta else row(old.read_bytes()))
                    assert base.run(tool,"--print-rpath",out,capture_output=True).stdout==request+b"\n"
                outcomes.append((data,r.returncode,r.stderr))
            assert outcomes[0]==outcomes[1]
            if policy=="ordinary":reference=outcomes[0]
            if policy=="guarded" or not delta:assert outcomes[0]==reference
            print(policy,delta,repr(request),outcomes[0][1],hashlib.sha256(outcomes[0][0]).hexdigest(),flush=True)

def proof(work,tree):
    env=dict(os.environ,LEAN_PATH=str(work)+":"+str(tree/".lake/build/lib/lean"))
    imports=["Batteries/Lean/LawfulMonad","Batteries/Tactic/OpenPrivate"]
    for m in imports:
        p=work/(m+".lean")
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_bytes(base.git(Path.home()/"Packages/mathlib4/.lake/packages/batteries","show",base.BATT+":"+m+".lean"))
    (work/"OneInput.lean").write_bytes(base.git(base.ROOT,"show",base.POSIX+":editor/proofs/OneInput.lean"))
    query=PUB/"query-locality"
    assets=[PUB/(m+".lean") for m in ["Public","Roster","Complete"]]+[
        PUB.parents[2]/"no-clobber/owner-move/source-proof/Frame.lean",PUB/"retirement/Retirement.lean",
        query/"Local.lean",query/"numeric/GeneralNumeric.lean",HERE.parents[1]/"Slot.lean",
        HERE/"FittingGuard.lean",HERE/"Agreement.lean"]
    for p in assets:shutil.copyfile(p,work/p.name)
    base.run("patch","--fuzz=0","-s","Public.lean",PUB/"posix.patch",cwd=work)
    for name in ("slot.patch","suffix.patch"):
        base.run("patch","--fuzz=0","-s","Slot.lean",HERE.parent/name,cwd=work)
    base.run("patch","--fuzz=0","-s","-p1","-i",HERE/"certificate.patch",cwd=work)
    (work/"GuardAudit.lean").write_text("import Slot\nimport Agreement\n#print axioms Fit.qualify\n#print axioms Fit.sameAssignment\n")
    for m in [*imports,"OneInput","FittingGuard","Agreement","Public","Roster","Complete","Frame","Retirement","Local","GeneralNumeric","Slot","GuardAudit"]:
        base.run("lean","-j1","-DwarningAsError=true","-DmaxHeartbeats=1500000","-o",m+".olean",m+".lean",cwd=work,env=env)
    base.run("leanchecker","--fresh","GuardAudit",cwd=work,env=env)
    package=work/"package"
    package.mkdir()
    pkg.providers(package)
    src=package/"first.so"
    pkg.build(package,src,0,False,True)
    _,va,*_=pkg.facts(src.read_bytes())
    pkg.build(package,src,va,False,True)
    predicted=package/"predicted.so"
    actual=package/"actual.so"
    report=base.run("lean",str(HERE.parents[1]/"Probe.lean"),cwd=work,capture_output=True,text=True,
        env=dict(env,FIT_ELF=str(src),FIT_PATH=pkg.NEW,FIT_RESULT=str(predicted)))
    assert report.stdout.strip()=="qualified"
    base.run(tree/".lake/build/bin/patchelf","--set-rpath",pkg.NEW,"--output",actual,src)
    assert predicted.read_bytes()==actual.read_bytes() and pkg.guest(actual)==(29,36)
    print("Guarded normal input qualified and published the exact source construction, guest 29/36",flush=True)

def run(work):
    tree=work/"editor"
    tree.mkdir()
    base.run("tar","-x","-C",tree,input=base.git(base.ROOT,"archive",base.POSIX+":editor"))
    for p in [PUB/"query-locality/demand.patch",PUB/"query-locality/numeric/operands.patch"]:
        base.run("patch","--fuzz=0","-s","-p1","-i",p,cwd=tree)
    dyn=tree/"Editor/Dynamic.lean"
    original=dyn.read_text()
    built=[]
    for name,sha in [("ordinary","26aedc6a15c54f3d73ed51af1ffa1eb1db7e84c5ca577dd9c93fd9835583a70d"),("guarded","1e291ca3e5673fbbb25862eec77d61a6f6339f5f7784acab6a58a6a46012de1b"),("unguarded","8a919633f18b193ccc557be95aa4ce42be4dae26c0b0c166d69b375c5b248d1f")]:
        if name=="guarded":base.run("patch","--fuzz=0","-s","-p1","-i",HERE/"preferred.patch",cwd=tree)
        if name=="unguarded":
            dyn.write_text(original.replace("  let (pool,indices) ← assign (Header.format src) (emit v.pool clean) refs request keepPool",
                "  let initial := emit v.pool clean\n  let (pool,indices) ← if !clean.isEmpty then pure (initial,[]) else assign (Header.format src) initial refs request keepPool"))
        base.run("lake","build","patchelf",cwd=tree)
        binary=work/name
        shutil.copy2(tree/".lake/build/bin/patchelf",binary)
        assert base.digest(binary)==sha
        built.append((name,binary))
        if name=="guarded":
            base.run(tree/"proofs/check",cwd=tree)
            evidence=work/"proof"
            evidence.mkdir()
            proof(evidence,tree)
    check(built,work)

if __name__=="__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-fitting-choice-") as w: run(Path(w))
