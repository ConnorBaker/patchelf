"""Rebuild the linked-state construction on the pinned source and optional four GNU controls."""
import argparse, gzip, hashlib, json, os, subprocess, tempfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
ORDER=["SectionRun","RowPair","SectionPair","StoredSections"]
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

def verify(sdk, tiers, inputs, w):
    b=json.load(gzip.open(HERE/"bindings.json.gz"))
    assert sha(sdk/"lean")==b["sdk"]
    for name, checksum in b["lower"].items():
        path=next(d/name for d in tiers if (d/name).is_file())
        assert sha(path)==checksum, name
    env=dict(os.environ,PATH=str(sdk)+":"+os.environ["PATH"],LEAN_PATH=os.pathsep.join(map(str,[w,*tiers])))
    for n in ORDER:
        src=HERE/(n+".lean")
        dst=w/src.name
        dst.write_bytes(src.read_bytes())
        assert sha(dst)==b["upper"][n]["source"]
        subprocess.run([sdk/"lean","-DwarningAsError=true","-o",n+".olean",dst.name],cwd=w,env=env,check=True)
        assert sha(w/(n+".olean"))==b["upper"][n]["olean"]
    subprocess.run([sdk/"leanchecker","--fresh","StoredSections"],cwd=w,env=env,check=True)
    if inputs:
        assert list(map(sha,inputs))==b["inputs"]
        env["ELF_STORED_SECTION_INPUTS"]="\n".join(map(str,inputs))
        actual=subprocess.check_output([sdk/"lean","-DwarningAsError=true",HERE/"SectionCases.lean"],cwd=w,env=env,text=True)
        assert actual==(HERE/"cases.txt").read_text()

if __name__=="__main__":
    a=argparse.ArgumentParser(__doc__)
    a.add_argument("--sdk",required=True,type=Path)
    a.add_argument("--tier",action="append",required=True,type=Path)
    a.add_argument("--input",action="append",type=Path,default=[])
    args=a.parse_args()
    with tempfile.TemporaryDirectory(prefix="elf-stored-sections-") as tmp:
        verify(args.sdk.resolve(),[p.resolve() for p in args.tier],[p.absolute() for p in args.input],Path(tmp))
