"""Source-only reconstruction. --donor may reuse any exactly matching project facet and direct imports."""
import argparse, gzip, hashlib, io, json, os, shutil, subprocess, sys, tarfile, tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
args=argparse.ArgumentParser(description=__doc__)
for option in ["repo","sdk","cli"]:
    args.add_argument("--"+option,type=Path,required=True)
args.add_argument("--donor",type=Path)
a=args.parse_args()
repo,sdk,cli=map(Path.resolve,[a.repo,a.sdk,a.cli])
def git(rev,path): return subprocess.check_output(["git","-C",repo,"show",rev+":"+path])
def read(path): return json.loads(gzip.decompress((here/path).read_bytes()))
def sha(b): return hashlib.sha256(b).hexdigest()
main,public=read("selected.json.gz"),read("public.json.gz")
old="aecca572"; selected="67ebc86f31a8fe78895b09354db19e3339d66e39"; origin="916683e28"
p="research/production-cli-parity/foreign-official-mips-pages/residual-consumers/backing-insertion/source-geometry/field-image/public-realization/joined-meaning/dynamic-name-owners"
route=json.loads(gzip.decompress(git(origin,p+"/proposal/public/routes.json.gz")))
generated=tarfile.open(fileobj=io.BytesIO(git(origin,p+"/proposal/public/generated-sources.tar.gz")))
def product(n,rev):
    path=n.replace(".","/")+".lean"
    return (cli/path).read_bytes() if n.startswith("Cli.") else git(rev,"lean/"+path)
def routed(n,h):
    x=route[h]
    return git(*x) if isinstance(x,list) else generated.extractfile(n+"-"+h[:9]+".lean").read()
with tempfile.TemporaryDirectory() as t:
    w=Path(t);src=w/"new/src";lib=w/"new/lib";proof=w/"proof"
    for x in [src,lib,proof]: x.mkdir(parents=True)
    (w/"new/version").write_bytes(git(selected,"version"))
    env=dict(os.environ,PATH=str(sdk/"bin")+":"+os.environ["PATH"],LEAN_PATH=str(proof)+":"+str(lib))
    def run(*argv,folder=src): subprocess.run(argv,cwd=folder,env=env,check=True)
    graph=public|main;done={}
    def build(n):
        if n in done:return
        r=graph[n]; deps=r["imports"]
        for k in deps:build(k)
        rel=Path(n.replace(".","/"));f=(src/rel).with_suffix(".lean");out=(lib/rel).with_suffix(".olean")
        f.parent.mkdir(parents=True,exist_ok=True);out.parent.mkdir(parents=True,exist_ok=True)
        f.write_bytes(product(n,selected) if n in main else routed(n,r["source"]));assert sha(f.read_bytes())==r["source"]
        oldsrc=(w/"old/src"/rel).with_suffix(".lean")
        if n in main:oldsrc.parent.mkdir(parents=True,exist_ok=True);oldsrc.write_bytes(product(n,old))
        donor=(a.donor/rel).with_suffix(".olean") if a.donor else None
        if donor and donor.is_file() and sha(donor.read_bytes())==r["olean"] and all(done[k]==h for k,h in deps.items()):
            for x in donor.parent.glob(donor.stem+".*"):
                if x.suffix in [".olean",".private",".server",".ir"]:shutil.copyfile(x,out.parent/x.name)
        else:run("lean","--root",src,"-DwarningAsError=true","-o",out,f)
        bound={}
        for path in subprocess.check_output(["lean","--deps",f],env=env,text=True).splitlines():
            z=Path(path)
            if z.is_relative_to(sdk):continue
            bound[".".join(z.relative_to(lib).with_suffix("").parts)]=sha(z.read_bytes())
        assert bound=={k:done[k] for k in deps}; done[n]=sha(out.read_bytes())
    for n in graph:build(n)
    run(sys.executable,here/"generate.py",w)
    prior="research/production-cli-parity/mips-runtime-debug/ordered-path-action"
    (proof/"OriginalCommand.lean").write_bytes(git("8ad287da",prior+"/OriginalCommand.lean"))
    (proof/"TagLaw.lean").write_bytes(git("83e09a3d","research/production-cli-parity/foreign-official-mips-pages/same-spelling-mode/natural-readback/TagLaw.lean"))
    for n in ["PriorAction","PolyPathProjection","Cases"]:shutil.copyfile(here/(n+".lean"),proof/(n+".lean"))
    seq="PriorAction TagLaw PolyPathProjection Old_insertDynamicString Old_replaceSlot Old_mipsPathMode Old_mipsGrowthVersions Old_setClassPath Old_mipsModePublication Old_flagFile OriginalCommand".split()
    laws=read("laws.json.gz")
    for n in seq:
        cert=laws[n]; source=proof/(n+".lean"); assert sha(source.read_bytes())==cert["source"]
        support={}
        for dep in subprocess.check_output(["lean","--deps",source],env=env,text=True).splitlines():
            z=Path(dep)
            if z.is_relative_to(sdk):continue
            support[".".join(z.relative_to(proof if z.is_relative_to(proof) else lib).with_suffix("").parts)]=sha(z.read_bytes())
        donor=(a.donor/(n+".olean")) if a.donor else None
        if donor and donor.is_file() and sha(donor.read_bytes())==cert["olean"] and support==cert["imports"]:
            for x in donor.parent.glob(n+".*"):
                if x.suffix in [".olean",".private",".server",".ir"]:shutil.copyfile(x,proof/x.name)
        else:run("lean","--root",proof,"-DwarningAsError=true","-o",n+".olean",n+".lean",folder=proof)
    for n in ["OriginalCommand","PolyPathProjection","PublicFile"]:run("leanchecker",n)
    fixture="research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/"
    (w/"guest").write_bytes(gzip.decompress(git("471decca",fixture+"source.gz")))
    envf=dict(__name__="variants");exec(git(origin,p+"/fixtures.py"),envf)
    for tag in [0x6ffffefc,0x7ffffffd]:
        for k,b in envf["variants"](w/"guest",tag):(w/f"guest-{tag:x}-{k}").write_bytes(b)
    run("lean","--run",proof/"Cases.lean",*sorted(w.glob("guest*")))
    raw=gzip.decompress(git("8d7683ef","research/production-cli-parity/mips-runtime-debug/selected-name-rights/fixtures/occupied-needed.elf.gz"))
    for n,v in [("free",0),("occupied",1)]: (w/(n+".elf")).write_bytes(raw[:2008]+bytes([v])+raw[2009:])
    (w/"provider.elf").write_bytes(gzip.decompress(git("471decca",fixture+"libfoo.gz")))
    for n,h in [("Fixtures","5baab627c8d091e650ee12af5001a1cbe10a3e01db4823c30ec9c140cb9d3244"),("PublicModeCases","6c3d8eea4178600211ee98cd2a2e2f3d28e2727f2252a01963502af3aaa0b93e")]:
        (w/(n+".lean")).write_bytes(routed(n,h))
    run("lean","--run","Fixtures.lean","provider.elf",folder=w)
    for n,tag in [("free.elf",0x6ffffefc),("provider.elf.prepared",0x7ffffffd)]:
        for k,b in envf["variants"](w/n,tag):(w/(n+"."+k)).write_bytes(b)
    extra=dict(__name__="same");exec(git(origin,p+"/proposal/same.py"),extra)
    for n,b in extra["make"]((w/"provider.elf.prepared.shared").read_bytes()):(w/n).write_bytes(b)
    for case in json.loads(git(origin,p+"/proposal/public/outputs.json")):
        n=case["name"];assert sha((w/n).read_bytes())==case["source"]
        (w/"request").write_bytes(b"$ORIGIN/libss" if n in ["same-index","other-index","provider.elf.prepared.shared","provider.elf.prepared.separate"] else b"/nonexistent:$ORIGIN/libs")
        run("lean","--run","PublicModeCases.lean",n,"request","cert",folder=w)
        for k,h in case["results"].items():assert sha((w/("cert"+k)).read_bytes())==h
    print(len(done),"source-bound modules;",sum(done[n]==r["olean"] for n,r in graph.items()),"byte-identical facets")
