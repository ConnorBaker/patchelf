"""Rebuild the source proof for the ordinary preferred interpreter resize and exercise its two consumers."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = runpy.run_path(str(HERE.parent/"Replay.py"))
ROOT = PARENT["REPO"]
ROUTE = PARENT["ROUTE"]
BASE = "915fcafb9329c138c173f923d177e923e5cfff4f"
PRODUCT = ["Editor/Header", "Editor/StringPool", "Editor/Output", "Editor/SearchPath", "Editor/Stack",
           "Editor/Section", "Editor/Versions", "Editor/Dynamic", "Editor/Interpreter", "Main"]
PROOFS = ["Projection", "Placed", "Padding"]
CORE = Path("Editor/Interpreter.lean")


def frozen(name):
    return subprocess.check_output(["git", "-C", ROOT, "show", f"{BASE}:{name}"])


def materialize(w):
    (w/"Editor").mkdir()
    for n in PRODUCT + ["Editor/DynamicPrefixProof"]:
        (w/(n+".lean")).write_bytes(frozen("editor/"+n+".lean"))
    prev = HERE.parent
    for name in ("Projection.lean", "Placed.lean"):
        shutil.copyfile(prev/"projected"/name, w/name)
    shutil.copyfile(prev/"Case.lean", w/"Case.lean")
    def patch(p):
        subprocess.run(["patch", "-s", "-p1", "-i", p], cwd=w, check=True)
    for p in ("interpreter.patch", "projected/reader.patch", "projected/driver.patch"):
        patch(prev/p)
    (w/"Case.lean").rename(w/"Joint.lean")
    for p in ("padding.patch", "roots.patch", "joint.patch"):
        patch(HERE/p)
    shutil.copyfile(HERE/"Padding.lean", w/"Padding.lean")
    hashes = json.loads((HERE/"cost.json").read_text())["source_hashes"]
    for n, expected in hashes.items():
        assert hashlib.sha256((w/(n+".lean")).read_bytes()).hexdigest() == expected, n


def reference_source(source):
    old = frozen("editor/"+str(CORE)).decode()
    a,b,c = old.index("private def resizedAt"), old.index("/-- Set the pathname"), old.index("/-- A successful changed-size")
    original_resize = old[a:b].replace("resizedAt","legacyAt").replace("def resize (","private def legacyResize (")
    original_set = old[old.index("def set (",b):c].replace("def set (","private def legacySet (").replace("← resize","← legacyResize")
    proofs = (HERE/"reference.proof").read_text().split("theorem legacy_set",1)
    extra = original_resize + proofs[0].rstrip() + "\n\n" + original_set + "theorem legacy_set" + proofs[1]
    return source.replace("end Editor.Interpreter",extra.rstrip()+"\n\nend Editor.Interpreter")


def inputs():
    original = frozen(PARENT["FIXTURE"])
    path = ROUTE[3]
    yield "official", original, path, True, True
    for label,pos,val,admitted in [("same-padding",335,11,True), ("occupied",333,11,False),
                                     ("old-name",309,original[309]^1,True), ("opaque",9,165,True)]:
        data = bytearray(original)
        data[pos] = val
        yield label,bytes(data),path,admitted,admitted
    yield "shrinking",original,"/ld",True,True
    yield "identity",original,"/lib/ld-linux-armhf.so.3",False,True


def execute(sdk,w,native=None):
    env = dict(os.environ, PATH=str(sdk)+":"+os.environ["PATH"], LEAN_PATH=str(w))
    lean = [sdk/"lean","-DwarningAsError=true","-DmaxHeartbeats=200000"]
    def run(argv,**kwargs):
        return subprocess.run(argv,cwd=w,env=env,check=True,**kwargs)
    for n in PRODUCT + PROOFS + ["Joint","Editor/DynamicPrefixProof"]:
        c = ["-c","generated.c"] if n=="Editor/Output" else []
        run([*lean,*c,"-o",n+".olean",n+".lean"])
    (w/"output.c").write_bytes(frozen("editor/Editor/output.c"))
    run(["cc","-shared","-fPIC","-I"+str(sdk.parent/"include"),"generated.c","output.c","-o","output.so"])
    cmd = [*lean,"--load-dynlib="+str(w/"output.so"),"--run","Main.lean"]
    observed = {}
    for label,data,path,qualified,success in inputs():
        src,dst=w/"original",w/"issued"
        src.write_bytes(data)
        cmds = [cmd] if native is None else [[native],cmd]
        results={}
        for key,argv in [("interp",["--set-interpreter",path]),("compound",["--page-size","4096","--set-interpreter",path,"--set-rpath",ROUTE[5]])]:
            seen=[]
            for tool in cmds:
                dst.write_bytes(b"sentinel")
                p=subprocess.run([*tool,*argv,"--output",dst,src],env=env,cwd=w,capture_output=True)
                assert (p.returncode==0)==success,(label,key,p.stderr)
                if not success: assert dst.read_bytes()==b"sentinel"
                seen.append((p.returncode,p.stderr.decode(),PARENT["digest"](dst)))
            assert len(set(seen))==1
            results[key]=list(seen[0])
            if key=="interp":
                msg=run([*lean,"--run",HERE/"First.lean",src,path,"certified" if qualified else "refused",dst],
                        capture_output=True,text=True).stdout.strip()
            elif qualified:
                run([*lean,"--run","Joint.lean",src,dst,path,ROUTE[5]],capture_output=True)
        observed[label]={"source":hashlib.sha256(data).hexdigest(),"qualification":msg,**results}
    recorded = HERE/"cases.json"
    assert observed==json.loads(recorded.read_text())
    for n in ("Padding","Main","Editor.DynamicPrefixProof"):
        run([sdk/"leanchecker","--fresh",n])
    report = run([*lean,HERE/"Audit.lean"],capture_output=True,text=True).stdout
    assert report == (HERE/"audit.log").read_text()
    # Verify the archived original functions in a final, separate module build.
    (w/CORE).write_text(reference_source((w/CORE).read_text()))
    run([*lean,"-o","Editor/Interpreter.olean",str(CORE)])
    run([sdk/"leanchecker","--fresh","Editor.Interpreter"])
    print("Seven original profiles, both public actions, sourced field equality and archived SET equality verified.")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("sdk",type=Path)
    cli.add_argument("--native",type=Path,help="optional f85aacb3 executable for exact native comparisons")
    a=cli.parse_args()
    if a.native:
        assert PARENT["digest"](a.native)=="f85aacb377f2570f244350098ce81a43d2ec3b913a540e7174e99c1bbd7d4431"
    with tempfile.TemporaryDirectory(prefix="armhf-padding-source-") as tmp:
        work=Path(tmp)
        materialize(work)
        execute(a.sdk.resolve(),work,a.native.resolve() if a.native else None)
