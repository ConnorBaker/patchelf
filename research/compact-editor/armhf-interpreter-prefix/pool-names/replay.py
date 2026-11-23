"""Cold source, kernel and ordinary file-action check for ARMhf pool/name projection."""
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
PADDING = runpy.run_path(str(HERE.parent/"padding"/"replay.py"))
PRODUCT = PADDING["PRODUCT"]
SUPPORT = PADDING["PROOFS"]
OWN = ["PoolFile", "Observed"]
COMPOUND = PADDING["ROUTE"]


def run(sdk, work):
    PADDING["materialize"](work)
    subprocess.run(["patch","-s","-p1","-i",HERE/"reader.patch"],cwd=work,check=True)
    for mod in OWN + ["PoolCase","PoolAudit"]:
        shutil.copyfile(HERE/(mod+".lean"),work/(mod+".lean"))
    env=dict(os.environ,PATH=str(sdk)+":"+os.environ["PATH"],LEAN_PATH=str(work))
    lean=[sdk/"lean","-DwarningAsError=true","-DmaxHeartbeats=200000"]
    def checked(args,**opts):
        return subprocess.run(args,cwd=work,env=env,check=True,**opts)

    for n in PRODUCT + SUPPORT + OWN + ["Editor/DynamicPrefixProof","Joint","PoolCase"]:
        c = ["-c","generated.c"] if n=="Editor/Output" else []
        checked([*lean,*c,"-o",n+".olean",n+".lean"])
    hashes=json.loads((HERE/"cost.json").read_text())["candidate_sources"]
    for mod,code in hashes.items():
        assert hashlib.sha256((work/(mod+".lean")).read_bytes()).hexdigest()==code,mod
    (work/"output.c").write_bytes(PADDING["frozen"]("editor/Editor/output.c"))
    checked(["cc","-shared","-fPIC","-I"+str(sdk.parent/"include"),"generated.c","output.c","-o","output.so"])
    main=[*lean,"--load-dynlib="+str(work/"output.so"),"--run","Main.lean"]
    src,mid,out=map(lambda n:work/n,["original","interp","compound"])
    src.write_bytes(PADDING["frozen"](PADDING["PARENT"]["FIXTURE"]))
    checked([*main,"--set-interpreter",COMPOUND[3],"--output",mid,src])
    checked([*main,*COMPOUND,"--output",out,src])
    for path,sha in [(mid,"fbee137905d391b616ab19700f73301461eaa6996d9d3f07bbe724a38eecfb1f"),(out,"d815cfe18f740254ac7ff62c90e5ff9381a6ddb695d8a94118b4703eb6841f4d")]:
        assert hashlib.sha256(path.read_bytes()).hexdigest()==sha
    cases=[]
    for args in (["Joint.lean",src,out,COMPOUND[3],COMPOUND[5]],["PoolCase.lean",mid,out]):
        cases.append(checked([*lean,"--run",*args],capture_output=True,text=True).stdout)
    for mod in ["Main","Observed","Editor.DynamicPrefixProof"]:
        checked([sdk/"leanchecker","--fresh",mod])
    audit=checked([*lean,"PoolAudit.lean"],capture_output=True,text=True).stdout.strip()
    result="".join(cases)+audit+"\n"
    assert result==(HERE/"cases.log").read_text(),result
    print(result,end="",flush=True)

    # Check original image/read, mechanically renamed; no duplicate reader in the product.
    prior=PADDING["frozen"]("editor/Editor/Dynamic.lean").decode()
    functions=prior[prior.index("private def image ("):prior.index("/-- Upstream selects")]
    functions=functions.replace("def image (","def previousImage (").replace("def read (","private def previousRead (")
    functions=functions.replace("v ← image b","v ← previousImage b")
    path=work/"Editor/Dynamic.lean"
    body,marker,end=path.read_text().rpartition("end Editor.Dynamic")
    path.write_text(body+functions+(HERE/"reference.proof").read_text()+"\n"+marker+end)
    checked([*lean,"-o","Editor/Dynamic.olean","Editor/Dynamic.lean"])
    checked([sdk/"leanchecker","--fresh","Editor.Dynamic"])


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("sdk",type=Path)
    options=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="armhf-name-proof-") as tmp:
        run(options.sdk.resolve(),Path(tmp))
