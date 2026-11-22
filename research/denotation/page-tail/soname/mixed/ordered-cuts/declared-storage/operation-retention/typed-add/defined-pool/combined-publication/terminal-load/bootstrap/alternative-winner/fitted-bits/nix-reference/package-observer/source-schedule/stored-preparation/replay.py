"""Validate the exact 151+4ccd research imports, compile the source preflight and replay its component controls."""
import argparse, gzip, hashlib, json, os, shutil, subprocess, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
RESEARCH = next(p for p in HERE.parents if p.name == "research")
osframe = RESEARCH / "production-cli-parity/ordinary-print-rpath/joint-elected/ordered-os-payloads/evidence/slice-reuse/OSPathFrame.lean"
objects = RESEARCH / "production-cli-parity/installed-nix-version-needs/growing-objects-source/source/ObjectSupport.lean"
RELOC = ["ProgramBacking", "AllocationBacking", "RelocationFields", "DirectRetention"]
ORDER = ["OSPathFrame", *RELOC, "Bare", "Versions", "VirtualRecord", "ObjectSupport", "Objects", "OriginalResources", "Visible", "Preparation", "OriginalPreparation"]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

def source(n):
    if n == "OSPathFrame":
        return osframe.read_text()
    if n == "ObjectSupport":
        # Recover only the extents/section/symbol callbacks used by this consumer.
        s = objects.read_text().replace("set_option maxHeartbeats 300000\n", "")
        return s[:s.index("theorem field_in_frame")] + s[s.index("theorem structuredObjects_eq"):]
    p = HERE.parent / "direct-retention" if n in RELOC else HERE
    return (p/(n+".lean")).read_text()

def replay(sdk,tiers,w,inputs=()):
    expected = json.load(gzip.open(HERE/"bindings.json.gz"))
    assert sha(sdk/"lean") == expected["lean"]
    paths = [w,*tiers]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,paths)), PATH=str(sdk)+os.pathsep+os.environ["PATH"])
    def run(*args,extra=None):
        return subprocess.run(args, cwd=w, env=env|(extra or {}), check=True, capture_output=True, text=True).stdout
    for rel,h in expected["lower"].items():
        p = next(d/rel for d in tiers if (d/rel).is_file())
        assert sha(p)==h, rel
    for n in ORDER:
        p=w/(n+".lean")
        p.write_text(source(n))
        assert sha(p)==expected["source"][n], n
        run(sdk/"lean","-DwarningAsError=true","-o",n+".olean",p.name)
        assert sha(w/(n+".olean"))==expected["olean"][n], n
    for name,h in expected["upperFacets"].items():
        assert sha(w/name)==h, name
    run(sdk/"leanchecker", *ORDER)
    run(sdk/"leanchecker", "--fresh", "OriginalPreparation")
    if inputs:
        assert [sha(p) for p in inputs]==expected["inputs"]
        shutil.copyfile(HERE/"Cases.lean",w/"Cases.lean")
        observed=run(sdk/"lean","-DwarningAsError=true","Cases.lean",extra={"ELF_STORED_SOURCE_PATHS":"\n".join(map(str,inputs))})
        assert observed==(HERE/"cases.txt").read_text()
    return env

if __name__=="__main__":
    ap=argparse.ArgumentParser(__doc__)
    ap.add_argument("--sdk",required=True,type=Path,help="Lean 4.29.1 bin directory")
    ap.add_argument("--tier",required=True,action="append",type=Path,help="parent tiers in returned-file, reader, integrated, normal order")
    ap.add_argument("--input",type=Path,action="append",default=[],help="optional controls in separated, overlap, all32, last31, libz.so.1 order")
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="elf-stored-preparation-") as temp:
        replay(args.sdk.resolve(),[p.resolve() for p in args.tier],Path(temp),[p.absolute() for p in args.input])
