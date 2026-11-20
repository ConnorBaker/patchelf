"""Count tracked Lean source at two immutable revisions for the real Patchelf.Main cone and project."""
import argparse, functools, json, re, subprocess
from pathlib import Path

p = argparse.ArgumentParser()
p.add_argument("repo", type=Path)
p.add_argument("revision", nargs="+")
a = p.parse_args()
def git(*args):
    return subprocess.check_output(["git", "-C", a.repo, *args]).decode()
def inventory(commit):
    names = [f for f in git("ls-tree","-r","--name-only",commit,"lean").splitlines() if f.endswith(".lean")]
    sources = {f[5:-5].replace("/","."):git("show",commit+":"+f).splitlines() for f in names}
    imports = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)")
    deps = {name:{m.group(1) for line in lines if (m:=imports.match(line))} & sources.keys() for name,lines in sources.items()}
    @functools.cache
    def closure(name):
        return {name}.union(*(closure(k) for k in deps[name]))
    def counts(group):
        return dict(files=len(group),physical=sum(len(sources[k]) for k in group),
                    nonblank=sum(bool(line.strip()) for k in group for line in sources[k]))
    return {"main":counts(closure("Patchelf.Main")),"tracked":counts(sources)}
print(json.dumps({commit:inventory(commit) for commit in a.revision},indent=2))
