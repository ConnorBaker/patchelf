"""Measure each actual import closure at this source cut, excluding the SDK, Cli package and C."""
from pathlib import Path
import argparse,json,re
p=argparse.ArgumentParser()
p.add_argument("--project",type=Path,required=True)
p.add_argument("--parent",type=Path,required=True)
args=p.parse_args();here=Path(__file__).resolve().parent
project=args.project
sources={p.stem:("research-parent",p) for p in (args.parent/"src").glob("*.lean")}
sources.update({p.stem:("research-new",p) for p in (here/"src").glob("*.lean")})
for f in (project/"Patchelf").rglob("*.lean"):
    sources[".".join(f.relative_to(project).with_suffix("").parts)]=("production",f)
for f in (project/"Patchelf.lean",project/"Main.lean"):
    if f.exists():sources[f.stem]=("production",f)
def count(n):
    seen=set()
    def visit(k):
        if k in seen:return
        seen.add(k);s=sources[k][1].read_text()
        for group in re.findall(r"^(?:(?:public|meta) )*import\s+([^\n]+)",s,re.M):
            for j in group.split():
                if j in sources:visit(j)
    visit(n)
    result={}
    for group in ["production","research-parent","research-new"]:
        fs=[sources[k][1] for k in seen if sources[k][0]==group]
        result[group]={"modules":len(fs),"physical":sum(len(f.read_text().splitlines()) for f in fs)}
    return result
print(json.dumps({n:count(n) for n in ("OccupiedMain","QualifiedOccupied","OccupiedCheck","CertifiedWitness")},indent=2))
