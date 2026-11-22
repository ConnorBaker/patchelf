"""Rebind only the changed Validate reverse in a peer-verified normal 2038804be tier."""
import os
import re
import subprocess
import shutil
from pathlib import Path

def build(sdk, base, out, repo, *, extra=None):
    old="2038804be"
    patches={"Patchelf.Elf.Validate":Path(__file__).with_name("program-extent.patch"),**(extra or {})}
    (out.parent/"version").write_bytes(subprocess.check_output(["git","show",old+":version"],cwd=repo))
    sources={str(f.relative_to(base).with_suffix("")).replace("/","."):f for f in base.rglob("*.lean")}
    deps={}
    for name,src in sources.items():
        if name.startswith("Patchelf."):
            path="lean/"+str(src.relative_to(base))
            if subprocess.check_output(["git","show",old+":"+path],cwd=repo)!=src.read_bytes(): raise ValueError(name)
        names={m.group(1) for m in re.finditer(r"(?m)^(?:public )?import (?:all )?([\w.]+)",src.read_text())}
        deps[name]=sorted(names & sources.keys())
    env={"PATH":str(sdk)+":"+os.environ["PATH"],"LEAN_PATH":str(out)+":"+str(base)}
    done=set();affected=[]
    def visit(n):
        if n in done:return
        done.add(n)
        for c in deps[n]:visit(c)
        if n in patches or any(c in affected for c in deps[n]):affected.append(n)
    visit("Patchelf.Main")
    for n,src in sources.items():
        if n in affected: continue
        for f in src.parent.glob(src.stem+".*"):
            if not f.is_file(): continue
            to=out/f.relative_to(base);to.parent.mkdir(parents=True,exist_ok=True)
            if not to.exists():
                try: os.link(f,to)
                except OSError: shutil.copyfile(f,to)
    for n in affected:
        src=sources[n]; path=src.relative_to(base); dest=out/path
        dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(src.read_bytes())
        if n in patches:
            subprocess.run(["patch","-s",dest],input=patches[n].read_bytes(),check=True,cwd=out)
        subprocess.run([sdk/"lean","-DwarningAsError=true","-o",path.with_suffix(".olean"),path],
                       env=env,cwd=out,check=True)
    return affected
