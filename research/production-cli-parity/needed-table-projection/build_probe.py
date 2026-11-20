"""Build the Lean comparison entry using the supplied production build's native link recipe."""
from pathlib import Path
import argparse, json, os, shlex, subprocess, re
p=argparse.ArgumentParser(description=__doc__)
for arg in ('project','lean','result'):
    p.add_argument('--'+arg,type=Path,required=True)
args=p.parse_args()
out=args.result.resolve();out.mkdir(parents=True,exist_ok=False)
src=Path(__file__).resolve().parent
lib=args.project.resolve()/'.lake'
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out,lib/'build/lib/lean',lib/'packages/Cli/.lake/build/lib/lean'])))
for name in ('TableProjection','CheckTables'):
    (out/(name+'.lean')).write_bytes((src/(name+'.lean')).read_bytes())
    subprocess.run([args.lean.resolve(),'-DwarningAsError=true','-DmaxHeartbeats=200000','-o',name+'.olean','-c',name+'.c',name+'.lean'],cwd=out,env=env,check=True)
subprocess.run([args.lean.resolve().with_name('leanc'),'-O3','-DNDEBUG','-c','CheckTables.c','-o','CheckTables.o'],cwd=out,env=env,check=True)
recipe=json.loads((lib/'build/bin/patchelf.trace').read_text())['log'][0]['message']
assert recipe.startswith('.> ')
cmd=shlex.split(recipe[3:]);cmd[cmd.index('-o')+1]=str(out/'check-tables')
assert sum(k.endswith('/Patchelf/Main.c.o.export') for k in cmd)==1
cmd=[str(out/'CheckTables.o') if k.endswith('/Patchelf/Main.c.o.export') else k for k in cmd]
subprocess.run(cmd,cwd=out,check=True)

(out/'Audit.lean').write_bytes((src/'Audit.lean').read_bytes())
with (out/'axioms.log').open('wb') as log:
    subprocess.run([args.lean.resolve(),'-DwarningAsError=true','-DmaxHeartbeats=200000','Audit.lean'],cwd=out,env=env,check=True,stdout=log,stderr=subprocess.STDOUT)
audit=(out/'axioms.log').read_text()
owned={n:len(re.findall('^OWNED '+n+' ',audit,re.M)) for n in ('CheckTables','TableProjection')}
axioms=sorted({a.strip() for xs in re.findall(r'depends on axioms: \[(.*?)\]',audit) for a in xs.split(',')})
assert all(owned.values()) and set(axioms)<={'propext','Quot.sound','Classical.choice'}
print(json.dumps(dict(owned=owned,axioms=axioms)))
