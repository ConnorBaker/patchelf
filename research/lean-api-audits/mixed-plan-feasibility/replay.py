"""Compile the proof on an authenticated 87a lower and regenerate the controls."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import struct
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
PRODUCT = "87a36c08603b3eb9d66351c56a867c80dec9245e"
ARCHIVE = ("research/production-cli-parity/runpath-runtime-refinement/shadow-provider/"
           "mapped-version-need/independent/versym-inputs.tar.gz")
def materialize(s):
    start = s.index("def mixedPathPlan")
    split = s.index("  let right :=", start)
    inputs = s[start:split].replace("def mixedPathPlan", "def inputs").replace(
        "(s : Source) : Except String Words", "(s : Source) : Except String Input")
    inputs += """  return ⟨m,areas,reads,pathChoices src text v s dyn first.field a [] reads blocked,
    pathChoices src text v s dyn first.field b [] reads blocked⟩
"""
    needle = "pathChoices src text v s dyn first.field a [] reads blocked"
    scan = s[s.index("  for x in "+needle,split):s.index("\ndef mixedPathSpelling ",split)]
    scan = scan.replace(needle, "p.left").replace("in right","in p.right").replace(
        " src paths reads"," src paths p.reads").replace("m.","p.m.").replace(
        "zip areas","zip p.areas").replace(" paths reads"," paths p.reads")
    return (HERE/"Feasible.lean.in").read_text().replace("-- INSERT ACTUAL SOURCE SCHEDULE AND SEARCH",
        inputs+"\ndef scan (src : ByteArray) (p : Input) : Except String Words := do\n"+scan.rstrip("\n"))

def main():
    parser = argparse.ArgumentParser()
    for n in ("repo","sdk_bin","lower"): parser.add_argument(n,type=Path)
    parser.add_argument("--research-ref",default="audit/lean-rebased-upstream")
    a = parser.parse_args()
    repo,sdk,lib = a.repo.resolve(),a.sdk_bin.resolve(),a.lower.resolve()
    get = lambda ref,path: subprocess.check_output(["git","-C",repo,"show",ref+":"+path])
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        env = dict(os.environ,PATH=str(sdk)+":"+os.environ["PATH"],LEAN_PATH=f"{work}:{lib}")
        def run(*cmd, **kw):return subprocess.run(cmd,cwd=work,env=env,check=True,**kw)
        ledger = json.loads(gzip.decompress((HERE/"lower.json.gz").read_bytes()))
        for n,rec in ledger.items():
            file = Path(*n.split("."))
            for suffix,k in [(".lean","source"),(".olean","artifact")]:
                assert hashlib.sha256((lib/file.with_suffix(suffix)).read_bytes()).hexdigest()==rec[k],n
            assert all(ledger[d]["artifact"]==h for d,h in rec["deps"].items())
        source = get(PRODUCT,"lean/Patchelf/Elf/MixedPathSpelling.lean").decode()
        (work/"Feasible.lean").write_text(materialize(source))
        for n in ["Check","Cases"]: (work/(n+".lean")).write_bytes((HERE/(n+".lean")).read_bytes())
        for n in ["Feasible","Check"]:run("lean","-DwarningAsError=true","-o",n+".olean",n+".lean")
        run("leanchecker","Check")
        with tarfile.open(fileobj=io.BytesIO(get(a.research_ref,ARCHIVE))) as archive:
            one = archive.extractfile("one").read()
        assert hashlib.sha256(one).hexdigest()=="654a6800286f303707c1319dacb1080dcd1a35090020a286aa6a270ed8a2dba3"
        cross = bytearray(one.replace(b"$ORIGIN/a\0",b"$ORIGIN/b\0"))
        (work/"both-b").write_bytes(cross)
        struct.pack_into("<I",cross,0x4064,31); (work/"busy").write_bytes(cross)
        struct.pack_into("<I",cross,0x4054,8); (work/"allbusy").write_bytes(cross)
        out = run("lean","-DwarningAsError=true","Cases.lean",stdout=subprocess.PIPE).stdout
        assert out == (HERE/"cases.log").read_bytes()
        print(out.decode(),end="")
if __name__=="__main__":
    main()
