"""Rebuild pool/election proofs on 10298194e with Lean 4.29.1."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FIRST = HERE.parent/"fresh-selection"
PREVIOUS = HERE.parents[1]/"pool-names"
BASE = runpy.run_path(str(FIRST/"replay.py"))
MAIN = BASE["MAIN"]
FILES = ["Editor/Header","Editor/StringPool","Editor/Versions","Editor/Section"]
UPPER = ["Editor/Dynamic","Editor/Interpreter","Editor/Stack","Editor/Output","Editor/SearchPath","Main"]
PROOF = ["Placed","Fresh","Winner","Publication","Exact","PoolFile","Observed","ShiftedWord"]


def materialize(w, shared, leaf=False):
    BASE["materialize"](w)
    def patch(p):
        subprocess.run(["patch","-s","-p1","-i",p],cwd=w,check=True)
    source = w/"Editor/Dynamic.lean"
    original = w/"Base.txt"
    original.write_bytes(source.read_bytes())
    patch(PREVIOUS/"reader.patch")
    second = w/"Read.txt"
    second.write_bytes(source.read_bytes())
    source.write_bytes(original.read_bytes())
    patch(HERE/"eof.patch")
    merged = subprocess.check_output(["git","merge-file","-p",source,original,second])
    source.write_bytes(merged)
    for n in ["PoolFile","Observed"]:
        shutil.copyfile(PREVIOUS/(n+".lean"),w/(n+".lean"))
    for n in ["Case","Mid"]:
        shutil.copyfile(HERE/(n+".lean"),w/(n+".lean"))
    if shared:
        for n in ["Installed","EOFBytes","ShiftedWord"]:
            shutil.copyfile(HERE/(n+".lean"),w/(n+".lean"))
        patch(HERE/"pool-file.patch")
        patch(FIRST/"shared.patch")
        for n,old,new in [("Projection","import Editor.Interpreter","import Editor.Header"),
                          ("Placed","import Projection","import Editor.Interpreter\nimport Projection"),
                          ("Observed","import PoolFile","import Editor.Dynamic\nimport PoolFile")]:
            p=w/(n+".lean")
            p.write_text(p.read_text().replace(old,new,1))
    else:
        shutil.copyfile(HERE/"historical-eof.lean",w/"EOFBytes.lean")
        (w/"ShiftedWord.lean").write_text((HERE/"historical-shifted.lean").read_text().replace("import OriginalField","import Projection"))

    if leaf:
        patch(HERE/"leaf.patch")
        shutil.copyfile(HERE/"EOFSpec.lean",w/"EOFSpec.lean")
        for n,old,new in [("Projection","import Editor.Header","import Editor.Interpreter"),
                          ("Placed","import Editor.Interpreter\n",""),("PoolFile","import Editor.Section\n",""),
                          ("Observed","import Editor.Dynamic\n",""),("Case","import ShiftedWord","import EOFSpec\nimport ShiftedWord"),
                          ("Case","q.names ho hr later (by intro w hw; simp [later] at hw; subst w; exact h)","q.names later (by intro w hw; simp [later] at hw; subst w; exact h) ho hr")]:
            path=w/(n+".lean");path.write_text(path.read_text().replace(old,new,1))


def watch(b):
    data=bytearray(b)
    ph=struct.unpack_from("<I",data,28)[0]
    count=struct.unpack_from("<H",data,44)[0]
    rows=[struct.unpack_from("<8I",data,ph+32*i) for i in range(count)]
    owner,=[u for u in rows if u[0]==1 and u[6]==4 and u[1]+u[4]==len(data)]
    struct.pack_into("<II",data,0x298,0x08049650,8)
    struct.pack_into("<I",data,0x650,owner[2]+owner[4]+1)
    data[0x320:0x329]=bytes.fromhex("a1 50 96 04 08 0f b6 00 c3")
    return data


def run(sdk,w,shared,leaf):
    materialize(w,shared,leaf)
    env={**os.environ, "PATH":str(sdk)+os.pathsep+os.environ["PATH"],"LEAN_PATH":str(w)}
    lean=[sdk/"lean","-DwarningAsError=true","-DmaxHeartbeats=200000"]
    def checked(args,**opts):
        return subprocess.run(args,cwd=w,env=env,check=True,**opts)
    deps=FILES+(["Projection","Installed","EOFBytes"]+UPPER if shared else ["EOFBytes"]+UPPER+["Projection"])+PROOF
    if leaf: deps=FILES+UPPER+["Projection","Installed","EOFSpec"]+PROOF
    for n in deps:
        checked([*lean,"-o",n+".olean",n+".lean"])
    report={"modules":len(deps),"Main_and_source":sum(len((w/(n+".lean")).read_bytes().splitlines()) for n in deps),
            "Main":sum(len((w/(n+".lean")).read_bytes().splitlines()) for n in MAIN+([] if leaf else ["EOFBytes","Installed","Projection"] if shared else ["EOFBytes"]))}
    variant = "proof-only" if leaf else "in-main" if shared else "unshared"
    expected = json.loads((HERE/"counts.json").read_text())[variant]
    assert (report["modules"], report["Main_and_source"], report["Main"]) == (
        expected["modules"], expected["main_and_all_proofs"], expected["runtime_import_graph"])
    assert {n:hashlib.sha256((w/(n+".lean")).read_bytes()).hexdigest() for n in deps} == expected["sha256"]
    print(json.dumps(report,sort_keys=True),flush=True)
    original,mid,watched=[w/n for n in ["original","mid","watched"]]
    original.write_bytes(BASE["original"]("tests/no-rpath-prebuild/no-rpath-i386"))
    checked([*lean,"--run","Sample.lean",original,"/lib/ld-linux-aarch64.so.1","exact",mid])
    assert hashlib.sha256(mid.read_bytes()).hexdigest()=="c144b3d3151427f1ca85397bbd8f772b7f5733d31797d1161cfe9ecbe87c6025"
    watched.write_bytes(watch(mid.read_bytes()))
    result=checked([*lean,"--run","Case.lean",mid,watched],capture_output=True,text=True).stdout
    assert result==(HERE/"cases.log").read_text(),result
    print(result,end="",flush=True)
    arm=w/"arm"
    arm.write_bytes(BASE["original"]("tests/no-rpath-prebuild/no-rpath-armhf"))
    checked([*lean,"--run","Mid.lean",arm,w/"arm-mid"])
    checked([*lean,"--run",HERE/"ArmEnd.lean",w/"arm-mid",w/"arm-out"])
    assert hashlib.sha256((w/"arm-out").read_bytes()).hexdigest()=="d815cfe18f740254ac7ff62c90e5ff9381a6ddb695d8a94118b4703eb6841f4d"
    armResult=checked([*lean,"--run",PREVIOUS/"PoolCase.lean",w/"arm-mid",w/"arm-out"],capture_output=True,text=True).stdout
    assert armResult==(HERE/"arm.log").read_text()
    print(armResult,end="",flush=True)
    # Compile and kernel-check the actual union; this also verifies absence of conflicting private names.
    (w/"JoinedEOF.lean").write_text("import Main\nimport Exact\nimport Observed\nimport ShiftedWord\n"+("import EOFSpec\n" if leaf else ""))
    checked([*lean,"-o","JoinedEOF.olean","JoinedEOF.lean"])
    checked([sdk/"leanchecker","--fresh","JoinedEOF"])
    checked([*lean,HERE/"Audit.lean"])
    # The product functions are private; compile the two pinned literal bodies into
    # a separate verification module with their original namespace/module name.
    reference = w/"reference"
    (reference/"Editor").mkdir(parents=True)
    old = BASE["original"]("editor/Editor/Dynamic.lean").decode()
    tail = old[old.index("private def tailPool?"):old.index("/-- The new pool needs")].replace("tailPool?","oldTail")
    place = old[old.index("private def place (v"):old.index("/-- Conservative marker")].replace("def place","def oldPlace").replace("tailPool?","oldTail")
    (reference/"Editor/Dynamic.lean").write_text((w/"Editor/Dynamic.lean").read_text()+
        "\nnamespace Editor.Dynamic\nopen Header\n"+tail+place+(HERE/"reference.proof").read_text()+"end Editor.Dynamic\n")
    subprocess.run([*lean,"-o","Editor/Dynamic.olean","Editor/Dynamic.lean"],cwd=reference,env=env,check=True)
    for parent in (w, w/"Editor"):
        for facet in parent.glob("*.olean*"):
            dest = reference/facet.relative_to(w)
            if not dest.exists():
                os.link(facet,dest)
    subprocess.run([sdk/"leanchecker","--fresh","Editor.Dynamic"],cwd=reference,
        env={**env,"LEAN_PATH":str(reference)},check=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("sdk",type=Path);p.add_argument("--unshared",action="store_true");p.add_argument("--in-main",action="store_true")
    options=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="i386-tail-proof-") as tmp:
        run(options.sdk.resolve(),Path(tmp),not options.unshared,not options.in_main and not options.unshared)
