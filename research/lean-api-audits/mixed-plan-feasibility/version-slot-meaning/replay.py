"""Replay the existing 87a native, seven independently projected role observations and two Lean lemmas."""
import argparse
import hashlib
import io
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile

PACKET = Path(__file__).resolve().parent
ARCHIVE = "research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/independent/versym-inputs.tar.gz"
CASES = "import,already,hidden,slot-one,lowbits,same-request,distinct-request"

def main():
    ap = argparse.ArgumentParser()
    for name in ("repo","sdk_bin","lower"): ap.add_argument(name,type=Path)
    ap.add_argument("--research-ref",default="audit/lean-rebased-upstream")
    a=ap.parse_args()
    lib=a.lower.resolve()
    sdk=a.sdk_bin.resolve()
    blob=subprocess.check_output(["git","-C",a.repo.resolve(),"show",a.research_ref+":"+ARCHIVE])
    with tarfile.open(fileobj=io.BytesIO(blob)) as arc: source=arc.extractfile("one").read()
    source=source.replace(b"$ORIGIN/a\0",b"$ORIGIN/b\0")
    assert hashlib.sha256(source).hexdigest()=="c9a834d5edea054edaf273129ac5adecee31fbf0062ea3f48cbc79620759c445"
    with tempfile.TemporaryDirectory() as temp:
        w=Path(temp)
        (w/"masks").mkdir()
        (w/"both-b").write_bytes(source)
        env=dict(os.environ,PATH=str(sdk)+":"+os.environ["PATH"],LEAN_PATH=f"{w}:{lib}",MASKS=CASES)
        def run(*cmd): return subprocess.check_output(cmd,cwd=w,env=env)
        actual=run("python3",PACKET/"controls.py")
        assert actual==(PACKET/"native.log").read_bytes()
        for n in ["BindingLaw","Masks"]: (w/(n+".lean")).write_bytes((PACKET/(n+".lean")).read_bytes())
        print(run("lean","-DwarningAsError=true","-o","BindingLaw.olean","BindingLaw.lean").decode(),end="")
        run("leanchecker","BindingLaw")
        actual=run("lean","-DwarningAsError=true","Masks.lean")
        assert actual==(PACKET/"real.log").read_bytes()
        print(actual.decode(),end="")
if __name__=="__main__":main()
