"""Reconstruct ordinary Main from verified imports and replay case 61 and its discriminators."""
import argparse
import ast
import gzip
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = "d632ecd59507e713a7c6eb1eeeb41e66efc42a8a"
FINAL = "dc100e970cfbf7e5e2814d077e4a8b01e8166ac8"
BASE = json.loads(gzip.decompress((HERE.parents[2]/"main.json.gz").read_bytes()))
LOWER = json.loads((HERE.parent/"later-results.json").read_text())["changed_bindings"]
ORDER = ["Patchelf.Elf.InitialLoadTail", "Patchelf.Elf.RebackPath", "Patchelf.CLI.Flags", "Patchelf.Main"]
sha = lambda b: hashlib.sha256(b).hexdigest()
def git(repo, rev, file):
    return sp.check_output(["git","-C",repo,"show",rev+":"+file])
def counts(data):
    lines=data.splitlines()
    return [len(lines),sum(bool(x.strip()) for x in lines)]
def run(repo,sdk,flat,ffi,work):
    assert sha((sdk/"lean").read_bytes())==BASE["sdk"]["lean"]
    if ffi is None:
        adapters=[n.value for n in ast.walk(ast.parse((HERE.parent/"later-scripts.py").read_text()))
                  if isinstance(n,ast.Constant) and isinstance(n.value,bytes) and b"LEAN_EXPORT" in n.value]
        assert len(adapters)==1
        source=work/"posix.c"; ffi=work/"ffi.so"
        source.write_bytes(git(repo,FINAL,"lean/ffi/posix.c")+adapters[0])
        sp.run(["cc","-shared","-fPIC","-I"+str(sdk.parent/"include"),source,"-o",ffi],check=True)
    assert sha(ffi.read_bytes())=="aea9d667c1d65333f9eaa2d5d59b123028b86af56d095d10266e32d981d3a1c1"
    prefix=work/"lean"; prefix.mkdir()
    env=dict(os.environ,PATH=str(sdk)+os.pathsep+os.environ["PATH"],LEAN_PATH=str(prefix),LEAN_BIN=str(sdk/"lean"))
    def lean(*args, **kw):
        return sp.check_output([sdk/"lean",*args],cwd=prefix,env=env,text=True,**kw)
    def fresh(module):
        f=module.replace(".","/")
        lean("-DwarningAsError=true","-o",f+".olean",f+".lean")
        deps=lean("--deps",f+".lean").splitlines()
        direct=[str(Path(s).relative_to(prefix).with_suffix("")).replace("/",".")
                for s in deps if Path(s).is_relative_to(prefix)]
        facets={k:sha((prefix/(f+k)).read_bytes()) for k in (".lean",".olean",".olean.private",".olean.server",".ir") if (prefix/(f+k)).exists()}
        sp.run([sdk/"leanchecker",module],cwd=prefix,env=env,check=True,capture_output=True)
        return dict(direct=direct,facets=facets)
    modules={}; bindings={}
    for name,row in BASE["modules"].items():
        if name in ORDER: continue
        f=name.replace(".","/")
        if name.startswith("Patchelf."):
            assert sha(git(repo,FINAL,"lean/"+f+".lean"))==row["sourceSHA"],name
        for suffix,digest in row["facets"].items():
            p=flat/(f+suffix)
            assert sha(p.read_bytes())==digest,p
            dest=prefix/(f+suffix); dest.parent.mkdir(exist_ok=True,parents=True); dest.symlink_to(p)
        modules[name]=[row["physical"],row["nonblank"],len(row["direct"])]
    (work/"version").write_bytes(git(repo,FINAL,"version"))
    for name in ORDER:
        f=name.replace(".","/")+".lean"
        src=git(repo,FINAL,"lean/"+f); dest=prefix/f
        dest.parent.mkdir(exist_ok=True,parents=True); dest.write_bytes(src)
        rec=fresh(name); bindings[name]=rec
        modules[name]=[*counts(src),len(rec["direct"])]
        if name==ORDER[0]: assert rec==LOWER[name],rec
    for name in ["Witness","Selected","Reasons"]:
        shutil.copyfile(HERE/(name+".lean"),prefix/(name+".lean"))
        bindings[name]=fresh(name)
    audit=lean("-DwarningAsError=true",str(HERE/"Audit.lean")).strip()
    prod=[s for s in sp.check_output(["git","-C",repo,"ls-tree","-r","--name-only",FINAL,"lean/Patchelf"],text=True).splitlines() if s.endswith(".lean")]
    prod_counts=[counts(git(repo,FINAL,s)) for s in prod]
    ref_counts=[counts(git(repo,PARENT,s)) for s in prod if not s.endswith("/RebackPath.lean")]
    def size(rows): return [len(rows),*map(sum,zip(*rows))]
    script=work/"61.sh"; script.write_bytes(git(repo,FINAL,"lean/tests/cases/61-cli-program-roles.sh"))
    main=work/"MainOnly.lean"; main.write_text("import Patchelf.Main\n")
    tool=work/"patchelf"
    tool.write_text("#!/bin/sh\nexec "+shlex.join([str(sdk/"lean"),"--load-dynlib="+str(ffi),"--run",str(main)])+' "$@"\n')
    tool.chmod(0o755)
    sp.run(["sh",script],env=dict(env,PATCHELF_BIN=str(tool)),check=True)
    from controls import cases
    return dict(product=FINAL,parent=PARENT,main=size(list(modules.values())),trackedPatchelf=size(prod_counts),
                parentTrackedPatchelf=size(ref_counts),bindings=bindings,audit=audit,
                full61=dict(script=sha(script.read_bytes()),exit=0),controls=cases(work,script,tool,env,lean))
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ["repo","sdk","flat"]: p.add_argument(arg,type=lambda s:Path(s).resolve())
    p.add_argument("ffi",nargs="?",type=lambda s:Path(s).resolve())
    args=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="case61-reback-") as d:
        print(json.dumps(run(**vars(args),work=Path(d)),indent=2))
