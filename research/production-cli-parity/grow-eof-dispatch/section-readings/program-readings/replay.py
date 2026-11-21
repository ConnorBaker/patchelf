"""Replay the proof-only change using the verified 0b94 public compiler prefix."""
import argparse, gzip, hashlib, json, os, runpy, shutil, subprocess, sys, tempfile
from pathlib import Path

BASE="0b94babb4b7da43fda713e8df01c111b86a35556"
NEW="01a3585530c377c07a2975a2ff21f2217be58d1c"
PUBLIC="72309fd237a936832016d7dede95bb231e42890b"
GROUP="research/production-cli-parity/foreign-official-mips-pages/osabi-path/nonmips/composed-i386/source-assessment/direct-construction/normal-product/semantic-stage/package-set/shared-action"
SECTION="4cebf698e9f4f63f8eec3015f79f5166f6634b95:research/production-cli-parity/grow-eof-dispatch/section-readings"
p=argparse.ArgumentParser()
for n in ("repo","parent","sdk-bin","upstream"):p.add_argument("--"+n,type=Path,required=True)
a=p.parse_args();here=Path(__file__).resolve().parent
sdk=a.sdk_bin.resolve()
def git(spec):
    return subprocess.check_output(["git","-C",a.repo.resolve(),"show",spec])
def sha(b):
    return hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory(prefix="patchelf-placed-program-") as tmp:
    d=Path(tmp);root=d/"joint";root.mkdir()
    old=git(PUBLIC+":"+GROUP+"/selected.json.gz")
    (d/"selected.json.gz").write_bytes(old)
    for n,r in json.loads(gzip.decompress(old)).items():
        stem=Path(*n.split("."))
        for ext,h in {".lean":r["source"],".olean":r["artifact"],**r["facets"]}.items():
            src=a.parent/stem.with_suffix(ext);target=root/stem.with_suffix(ext)
            assert sha(src.read_bytes())==h,n
            target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,target)
    for n in ["GrowEOF","LayoutEngine"]:
        rel=Path("Patchelf/Elf")/(n+".lean")
        dest=d/"work"/rel;dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(root/rel,dest)
    subprocess.run(["patch","--silent","-p2"],cwd=d/"work",input=gzip.decompress((here/"product.patch.gz").read_bytes()),check=True)
    (d/'version').write_bytes(git(BASE+":version"))
    subprocess.run([sys.executable,here/"reverse.py",d,sdk],check=True)
    assert json.load(gzip.open(d/"bindings.json.gz"))==json.load(gzip.open(here/"bindings.json.gz"))
    env=dict(os.environ,LEAN_PATH=str(root),PATH=str(sdk)+":"+os.environ["PATH"])
    def run(*args):
        return subprocess.check_output(args,cwd=root,env=env)
    (root/"Acceptance.lean").write_bytes(gzip.decompress((here/"Acceptance.lean.gz").read_bytes()))
    for name in ["Geometry","API"]:(root/(name+".lean")).write_bytes(git(SECTION+"/"+name+".lean"))
    shutil.copyfile(here/"Ordinals.lean",root/"Ordinals.lean")
    for name in ["Ordinals","Geometry","Acceptance"]:
        run("lean","-DwarningAsError=true","-o",name+".olean",name+".lean")
    orig=git("2b4b49d3:tests/no-rpath-prebuild/no-rpath-amd64");(d/'orig').write_bytes(orig)
    subprocess.run([sys.executable,here/'links.py',d],check=True)
    decoded=run("lean","--run",here/"Links.lean",*(d/(n+".elf") for n in ("original","interp","dynamic","both","without")))
    assert decoded==(here/"links.log").read_bytes()
    out=d/"encoder";out.mkdir()
    report=json.loads((here/"receipt.json").read_text())
    assert run("lean","--run",here/"EncoderCases.lean",d/"orig",out).decode().splitlines()==report["encoderReadings"]
    assert {p.name:sha(p.read_bytes()) for p in out.iterdir()}==report["encoderOutput"]
    sig=dict(json.loads(line) for line in run("lean","API.lean").splitlines())
    assert sha(json.dumps(sig,sort_keys=True).encode())==json.loads((here/"receipt.json").read_text())["publicSignatures"]
    for n in ("Compatibility.lean","RoleCases.lean"):(root/n).write_bytes(git(PUBLIC+":"+GROUP+"/"+n))
    run("lean","-DwarningAsError=true","-o","Compatibility.olean","Compatibility.lean")
    run("leanchecker","-v","Patchelf.Main","Patchelf.Elf.Encoder","GroupedConstruction","Compatibility","Acceptance","Geometry","Ordinals")
    src=d/"source.elf";src.write_bytes(git("2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386"))
    (d/"fixtures.py").write_bytes(git(PUBLIC+":"+GROUP+"/fixtures.py"));runpy.run_path(str(d/"fixtures.py"))["extents"](src,d)
    cpp=a.upstream.resolve();assert sha(cpp.read_bytes())=="48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
    for n,extra in [("upstream",[]),("different-mode",["--force-rpath"])]:
        run(cpp,"--set-os-abi","Linux",*extra,"--set-rpath","$ORIGIN/libs","--output",d/(n+".elf"),src)
    (root/"Initial.lean").write_text('import GroupedConstruction\n#eval _root_.main ["--set-os-abi","Linux","--set-rpath","$ORIGIN/libs","--output","../actual-main.elf","../source.elf"]\n')
    run("lean","Initial.lean")
    assert run("lean","-DwarningAsError=true","-o","RoleCases.olean","RoleCases.lean")==git(PUBLIC+":"+GROUP+"/controls.log")
    print("Verified the compiler graph, original statements, program geometry and 24 ordinary command outputs.")
