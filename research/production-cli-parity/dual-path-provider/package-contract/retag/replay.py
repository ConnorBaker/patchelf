"""Rebuild historical and new proof sources on a source/facet-bound homogeneous 912 prefix."""
from contextlib import redirect_stdout
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git","-C",here,"rev-parse","--show-toplevel"],text=True).strip())
research = repo / "research"
historical = research/"lean-api-audits/ordered-edit-observation/retag/validity/replay.py"
spec = importlib.util.spec_from_file_location("retag_history",historical)
base = importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)
sdk, lower, original, output = (Path(p).resolve() for p in sys.argv[1:])
manifest = research/"production-cli-parity/cli-completeness-5df/effective-nodeflib-laws/shared-command/joined-912e9c71f/public/bindings.json.gz"
declared = json.loads(gzip.decompress(manifest.read_bytes()))
sha = lambda b:hashlib.sha256(b).hexdigest()
assert sha(original.read_bytes())=="f03991fe39046b1fa6769773433ac103bcef0c71a25fe661fa99bd352f41041f"
assert sha(output.read_bytes())=="9d16ba9a31bed0c754902463e6d339a7b6a5b407fc8393d73717360ced95fb01"
product = "912e9c71f720acba80fd6ded84fa51b76ca7d18b"
seen = set()
def verify(m):
    if m in seen: return
    seen.add(m)
    row=declared[m]
    src = lower.joinpath(*m.split("."))
    source = src.with_suffix(".lean").read_bytes()
    assert sha(source)==row["source"],m
    if m.startswith("Patchelf."):
        path = src.relative_to(lower).with_suffix(".lean")
        assert source==subprocess.check_output(["git","-C",repo,"show",product+":lean/"+str(path)]),m
    for ext,h in row["facets"].items():
        assert sha(src.with_suffix(ext).read_bytes())==h,(m,ext)
    for dep,h in row["deps"].items():
        assert h == declared[dep]["artifact"],(m,dep)
        verify(dep)
for root in ["Patchelf.CLI.Flags","Patchelf.Elf.GrowEOF","Patchelf.Elf.PrintedRunpath",
             "Patchelf.Elf.RuntimePathStop","Patchelf.Elf.ShrinkPath","Patchelf.Elf.Writer","Patchelf.Elf.Splice"]:
    verify(root)
record={"product":product,"product_modules":len(seen),"product_facets":sum(len(declared[m]["facets"]) for m in seen),
        "project_edges":sum(len(declared[m]["deps"]) for m in seen),"source":sha(original.read_bytes()),"output":sha(output.read_bytes())}
with tempfile.TemporaryDirectory(prefix="retag-package-") as tmp:
    w=Path(tmp)
    with redirect_stdout(sys.stderr):
        invoke=base.build(sdk,lower,w)
    def run(args):
        try: return invoke(args)
        except subprocess.CalledProcessError as e:
            print(e.stdout,e.stderr,file=sys.stderr)
            raise
    # Check the earlier research graph rebuilt by the shared historical driver.
    legacy=historical.parent.parent
    receipt=json.loads((legacy/"checked.json").read_text())["sources"]
    for m,item in receipt.items():
        srcfile=w/(m+".lean")
        leaf=srcfile if srcfile.exists() else legacy/(m+".lean")
        assert sha(leaf.read_bytes())==item["source"],m
        deps=run(["lean","--deps",leaf]).splitlines()
        assert {Path(d).stem:sha(Path(d).read_bytes()) for d in deps}==item["direct"],m
        assert sha((w/(m+".olean")).read_bytes())==item["olean"],m
    selector = "research/production-cli-parity/dual-path-provider/normalize/selector/Selected.lean"
    (w/"Selected.lean").write_bytes(subprocess.check_output(["git","-C",repo,"show","3c3551ddd:"+selector]))
    for m in ["Runtime","Qualify","Publication","Cases"]:
        (w/(m+".lean")).write_bytes((here/(m+".lean")).read_bytes())
    mods={}
    for m in ["Selected","Runtime","Qualify","Publication","Cases"]:
        text=run(["lean","-DwarningAsError=true","-o",m+".olean",m+".lean"])
        mod={"sha256":sha((w/(m+".lean")).read_bytes()),"physical":len((w/(m+".lean")).read_text().splitlines()),"imports":{}}
        for path in map(Path,run(["lean","--deps",m+".lean"]).splitlines()):
            mod["imports"][path.name]=sha(path.read_bytes())
        mods[m]=mod
        if m=="Publication": record["axioms"]=text.strip()
    run(["leanchecker","Publication"])
    joined=(w/"Joined.lean").read_text()
    start=joined.index("theorem validatedOriginal")
    end=joined.index(" :\n    let predicted",start)
    binders=joined[start:end]
    # Some lines contain multiple binders. Extract at all top-level parenthesized positions.
    params=[]
    body=binders[len("theorem validatedOriginal "):]
    depth=0
    for i,ch in enumerate(body):
        if ch=="(":
            if depth==0: left=i+1
            depth+=1
        if ch==")":
            depth-=1
            if depth==0: params.extend(body[left:i].split(" : ",1)[0].split())
    probe="import Publication\nopen Patchelf Patchelf.Elf Patchelf.CLI OrderedRetag\nnamespace ProofApplication\n"
    probe+=binders.replace("theorem validatedOriginal","def application",1)
    probe+=" (refs : Array (Nat × ByteArray)) (rights : RetagPackage.Rights src (RetagPackage.writes (tab.offset.val+i*16)) refs) (ctx : RetagPackage.Context Dir Obj) (ordinal : Nat) :=\n"
    probe+="  rights.publish ctx ordinal (validatedOriginal "+" ".join(params)+")\nend ProofApplication\n#print axioms ProofApplication.application\n"
    (w/"VerifyApplication.lean").write_text(probe)
    record["actual_application"]=run(["lean","-DwarningAsError=true","-o","VerifyApplication.olean","VerifyApplication.lean"]).strip()
    run(["leanchecker","VerifyApplication"])

    record["new"]=mods
    def cone(m):
        counts={}
        def visit(n):
            if n in counts: return
            if n.startswith(("Patchelf.","Cli.")):
                counts[n]=declared[n]["physical"]
                for child in declared[n]["deps"]: visit(child)
                return
            path=w/(n+".lean")
            if not path.is_file(): path=legacy/(n+".lean")
            counts[n]=len(path.read_text().splitlines())
            for d in map(Path,run(["lean","--deps",path]).splitlines()):
                if d.is_relative_to(lower):
                    visit(".".join(d.relative_to(lower).with_suffix("").parts))
                elif d.is_relative_to(w): visit(d.stem)
        visit(m)
        return {"modules":len(counts),"physical":sum(counts.values())}
    record["cones"]={m:cone(m) for m in ["Joined","Runtime","Qualify","Publication"]}
    old=original.read_bytes()
    # Change only e_shoff while preserving the entire program header table.
    bad=bytearray(old)
    struct.pack_into("<Q",bad,40,len(old)+64)
    (w/"bad-sht").write_bytes(bad)
    # Alter only DYNAMIC.sh_link, so the independent PT consumer retains names.
    bad=bytearray(old)
    shoff,=struct.unpack_from("<Q",bad,40)
    stride,count,shstr=struct.unpack_from("<HHH",bad,58)
    dyn,= [shoff+i*stride for i in range(count) if struct.unpack_from("<I",bad,shoff+i*stride+4)==(6,)]
    struct.pack_into("<I",bad,dyn+40,shstr)
    (w/"bad-link").write_bytes(bad)
    cases=["lean","-DwarningAsError=true","--run","Cases.lean"]
    record["cases"]=[run(cases+[original,output,"1043560","/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib"]).strip(),
                     run(cases+["malformed-sht",w/"bad-sht"]).strip(),run(cases+["section-link",w/"bad-link"]).strip()]
print(json.dumps(record,indent=2))
