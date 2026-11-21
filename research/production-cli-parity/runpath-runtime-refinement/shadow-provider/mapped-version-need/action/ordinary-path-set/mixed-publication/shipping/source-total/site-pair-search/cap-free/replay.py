"""Rebind the actual normal publication proof over an existing exact 4f compiled tier."""
import argparse, gzip, hashlib, json, os, shutil, subprocess, tarfile, tempfile
from pathlib import Path as P
from fixtures import create
from compare import sources

HERE=P(__file__).resolve().parent
TOP=HERE.parent
FINAL="6161dbfd233c6f8668f8e2bbca5d3618c9c0ca0d"
p=argparse.ArgumentParser(description=__doc__)
p.add_argument("repo",type=P);p.add_argument("prefixes",help="colon-separated 4f original proof roots")
p.add_argument("fixture",type=P,help="tar with ordinary one,old.so,both.so package")
p.add_argument("--guest",nargs=2,type=P,metavar=("QEMU","SYSROOT"))
args=p.parse_args();repo=args.repo.resolve();tiers=[P(t).resolve() for t in args.prefixes.split(os.pathsep)]
def git(pin, path):return subprocess.check_output(["git","-C",repo,"show",pin+":"+str(path)])
def find(path):return next(t/path for t in tiers if (t/path).is_file())
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def run(argv,cwd,env):
    proc=subprocess.run(argv,cwd=cwd,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if proc.returncode:raise RuntimeError((argv,proc.stdout))
    return proc.stdout
before=json.load(gzip.open(HERE/"before.gz"))
affected=(HERE/"upper-order").read_text().splitlines()
with tempfile.TemporaryDirectory(prefix="cap-free-source-") as tmp:
    work=P(tmp); lib=work/"product"/"lean";lib.mkdir(parents=True)
    env={**os.environ,"LEAN_PATH":str(lib)}
    (lib.parent/"version").write_bytes(git(FINAL,"version"))
    for name,row in before.items():
        stem=P(name.replace(".","/"))
        for e,h in {".lean":row["source"],".olean":row["artifact"],**row["facets"]}.items():
            base=find(stem.with_suffix(e));assert digest(base)==h,(name,e)
            dst=lib/stem.with_suffix(e);dst.parent.mkdir(parents=True,exist_ok=True)
            if name not in affected: dst.symlink_to(base.resolve())
            elif e==".lean":
                if name.startswith("Patchelf."):dst.write_bytes(git(FINAL,"lean/"+str(stem.with_suffix(e))))
                elif name=="Q":shutil.copyfile(TOP/"Q.lean",dst)
                elif name in ["CertifiedPlan","PublicAction"]:shutil.copyfile(HERE/dst.name,dst)
                else:shutil.copyfile(base,dst)
    sources(repo,lib,HERE)
    slot=P("Patchelf/Elf/MixedPathSpelling.lean")
    (lib/slot).write_bytes(git("05e9f42c","lean/"+str(slot)))
    for f in [slot,P("OriginalBinding.lean")]:
        run(["lean","-DwarningAsError=true","-o",f.with_suffix(".olean"),f],lib,env)
    run(["leanchecker","OriginalBinding"],lib,env)
    (lib/slot).write_bytes(git(FINAL,"lean/"+str(slot)))
    for name in affected:
        f=P(name.replace(".","/")).with_suffix(".lean")
        print(run(["lean","-DwarningAsError=true","-o",f.with_suffix(".olean"),f],lib,env),end="")
    sources(repo,lib,HERE)
    shutil.copyfile(HERE/"Terminator.lean",lib/"Terminator.lean")
    for n in ["Terminator","ExactSlot","ExactCaller"]:
        print(run(["lean","-DwarningAsError=true","-o",n+".olean",n+".lean"],lib,env),end="")
    run(["leanchecker","Patchelf.Main","OriginalCommand","Q","ExactCaller"],lib,env)
    cases=work/"cases"
    with tarfile.open(args.fixture) as tar:
        one=tar.extractfile("one").read();create(cases,one)
        (cases/"both-b").write_bytes(one.replace(b"$ORIGIN/a\0",b"$ORIGIN/b\0"))
        for d,src,name in [("a","both.so","VER_2"),("b","old.so","libchoice.so")]:
            (cases/d).mkdir();(cases/d/name).write_bytes(tar.extractfile(src).read())
    accepted={"both-b","257","320","extended-1024","ro-8192","ro-65536","ro-262144","single"}
    denied={"63","4097","extended-2048","locked-1024","ro-held-65536","full-8192","duplicate"}
    for name in sorted(accepted|denied):
        f=cases/name;f.chmod(0o755);out=cases/(name+".actual");out.write_bytes(b"sentinel")
        result=run(["lean",TOP/"Actual.lean"],cases,{**env,"PKG":str(f)})
        good=name in accepted
        assert (result=="0\n")==good,(name,result)
        if good:
            expected=json.loads((HERE/"predictions.json").read_text())[name]
            assert digest(out)==expected,(name,digest(out))
        else:
            assert out.read_bytes()==b"sentinel" and result=="patchelf: distinct runtime DYNAMIC rows require another placement\n1\n",(name,result)
        if good and args.guest:
            out.chmod(0o755);qemu,sysroot=map(lambda x:x.resolve(),args.guest)
            for guest,code in [(f,35),(out,88)]:
                for eager in [[],["-E","LD_BIND_NOW=1"]]:
                    r=subprocess.run([qemu,"-L",sysroot,*eager,guest],cwd=cases,capture_output=True,env={"LC_ALL":"C","PATH":"/usr/bin:/bin"})
                    assert (r.returncode,r.stderr)==(code,b""),(name,eager,r)
    original=git("f7945ebfa",P(HERE.relative_to(repo)).parent.parent/"joint-source-4f"/"ordinary"/"original"/"OriginalCases.lean")
    (work/"OriginalCases.lean").write_bytes(original)
    caseslist="both-b,257,extended-1024,ro-65536,ro-262144,locked-1024,ro-held-65536,single,duplicate"
    print(run(["lean",work/"OriginalCases.lean"],cases,{**env,"CASES":caseslist}),end="")
    print("PASS original-source publication, exact successful bytes, original diagnostics and guards")
