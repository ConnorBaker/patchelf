"""Count tracked Lean files and the normal entry's project import closure."""
import argparse,json,re,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument("repo",type=Path);p.add_argument("revisions",nargs="+");a=p.parse_args()
def git(*args):return subprocess.check_output(["git","-C",a.repo,*args])
out={}
for rev in a.revisions:
    paths=[p for p in git("ls-tree","-r","--name-only",rev,"lean").decode().splitlines() if p.endswith(".lean")]
    bodies={p:git("show",f"{rev}:{p}").decode() for p in paths};mods={p[5:-5].replace("/","."):p for p in paths}
    done=set();queue=["Patchelf.Main"];external=set()
    while queue:
        m=queue.pop()
        if m in done:continue
        done.add(m)
        for n in re.findall(r"^(?:public )?(?:meta )?import (?:all )?([\w.]+)",bodies[mods[m]],re.M):
            if n in mods:queue.append(n)
            else:external.add(n)
    def total(ps):
        lines=[l for f in ps for l in bodies[f].splitlines()]
        return {"files":len(ps),"physical":len(lines),"nonblank":sum(bool(l.strip()) for l in lines)}
    out[rev]={"normal":total([mods[m] for m in done]),"tracked":total(paths),"external":sorted(external)}
print(json.dumps(out,indent=2))
