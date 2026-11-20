"""Recompile the previous generic-role and stored-SONAME migration equations on the 9796 interpreter."""
from pathlib import Path
import argparse,os,subprocess,json,shutil,hashlib
p=argparse.ArgumentParser(description=__doc__)
for name in ('sdk','stage','production','out'):
    p.add_argument('--'+name,type=lambda x:Path(x).resolve(),required=True)
a=p.parse_args()
here=Path(__file__).resolve().parent.parent/'comparison'
a.out.mkdir()
lean=a.sdk/'bin/lean'
cli=a.production/'lean/.lake/packages/Cli/.lake/build/lib/lean'
def compile(folder,modules,earlier=()):
    w=a.out/folder.name;w.mkdir()
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,(w,*earlier,a.stage/'olean',cli))))
    for m in modules:
        src=w/(m+'.lean');shutil.copy(folder/src.name,src)
        log=subprocess.check_output([lean,'-j1','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',w/(m+'.olean'),src],env=env,cwd=w)
        (w/(m+'.log')).write_bytes(log)
    return w
g=compile(here,['BaselineAction','ActionComparison','NormalDomain'])
s=compile(here/'soname',['OldLinked','OldVersion','OldRelocs','OldPublic','Sources','Equivalence','AllDomains'],[g])
assert (g/'NormalDomain.log').read_bytes()==(here/'normal-domain.log').read_bytes()
assert (s/'AllDomains.log').read_bytes()==(here/'soname/AllDomains.log').read_bytes()
# Bind the generated NEEDED definitions to the current core and command-level qualifier expressions.
proof=(g/'NormalDomain.lean').read_text()
for m,name,end in [('NeededAction','qualifyStored','theorem stored_computes'),('RemovalAction','qualifyRemoval','private local instance'),('CommandSource','qualifyAdd','def qualifyRemove'),('CommandSource','qualifyRemove','theorem add_reached')]:
    body=(a.stage/(m+'.lean')).read_text().split('def '+name+' (',1)[1].split(end,1)[0]
    body=body.replace('Soname.qualifyAction','original').replace('RawNeeded.qualifyStored','oldQualifyStored').replace('RawNeeded.qualifyRemoval','oldQualifyRemoval')
    assert 'def old'+name[0].upper()+name[1:]+' ('+body in proof,name
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
result={f.stem:{'source':sha(f),'artifact':sha(f.with_suffix('.olean')),'log':sha(f.with_suffix('.log'))} for w in [g,s] for f in w.glob('*.lean')}
(a.out/'records.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
