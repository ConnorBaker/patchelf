"""Bind the complete VM program to an authenticated original normal AOT and this trial's changed Git sources."""
import argparse, gzip, hashlib, json, os, subprocess
from pathlib import Path
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
p=argparse.ArgumentParser()
for name in ['repo','sdk','base','lib','proof']:p.add_argument(name,type=Path)
p.add_argument('rev');a=p.parse_args()
base=json.load(gzip.open(a.base));modules=base['modules'];env=os.environ|{'LEAN_PATH':f'{a.proof}:{a.lib}','PATH':f'{a.sdk}:'+os.environ['PATH']}
reverse={'Patchelf.CLI.PathRows','Patchelf.CLI.Flags','Patchelf.Main'}
def run(*args):return subprocess.check_output(args,cwd=a.lib,env=env,text=True)
def where(n):
    f=Path(*n.split('.'))
    return (a.lib if n in modules else a.proof)/f
def file(n,ext):return Path(str(where(n))+ext)
def deps(n):
    out=run(a.sdk/'lean','--deps',file(n,'.lean')).splitlines(); prefixes=[a.lib,a.proof]
    return sorted({'.'.join(Path(f).relative_to(root).with_suffix('').parts) for f in out for root in prefixes
                   if Path(f).is_relative_to(root) and not (root==a.proof and Path(f).is_relative_to(a.lib))})
result={}
for n,old in modules.items():
    src=file(n,'.lean');facets={ext:sha(file(n,ext)) for ext in old['facets']}
    if n in reverse:
        raw=subprocess.check_output(['git','-C',a.repo,'show',a.rev+':lean/'+old['source']])
        assert raw==src.read_bytes() and deps(n)==old['direct'],n
    else:
        assert sha(src)==old['sourceSHA'] and facets==old['facets'],n
    result[n]=dict(direct=old['direct'],source=sha(src),facets=facets,physical=len(src.read_bytes().splitlines()))
for n in ['PoolOverwrite','DefaultPlacement','WholeSoname']:
    s=file(n,'.lean'); result[n]=dict(direct=deps(n),source=sha(s),physical=len(s.read_bytes().splitlines()),
                                      facets={'.olean':sha(file(n,'.olean'))})
for n in [*sorted(reverse),'PoolOverwrite','DefaultPlacement','WholeSoname']:
    lib=a.lib if n in modules else a.proof
    path=str(a.lib) if n in modules else f'{a.proof}:{a.lib}'
    subprocess.run([a.sdk/'leanchecker',n],cwd=lib,env=env|{'LEAN_PATH':path},check=True)

def cost(ns):return [len(ns),sum(result[n]['physical'] for n in ns),sum(len(result[n]['direct']) for n in ns)]
print(json.dumps(dict(lean=run(a.sdk/'lean','--version').strip(),revision=a.rev,originalLedger=sha(a.base),
                      reused=len(modules)-len(reverse),reverse=sorted(reverse),main=cost(modules),withProofs=cost(result),modules=result),sort_keys=True))
