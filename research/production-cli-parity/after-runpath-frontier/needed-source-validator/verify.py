"""Fresh-build the ten research modules against a single source-matched Lean package build."""
import argparse,hashlib,json,os,re,subprocess,time
from pathlib import Path
args=argparse.ArgumentParser(description=__doc__)
for a in ('repo','lean','production','out'):
    args.add_argument('--'+a,required=True,type=Path)
a=args.parse_args()
prod=a.production.resolve()
repo=a.repo.resolve()
out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
src=out/'src';src.mkdir();imports=out/'imports';imports.mkdir()
here=Path(__file__).resolve().parent
ref='1fc1742'
def git(p,*cmd):
    return subprocess.check_output(['git','-C',str(p),*cmd])
head=git(repo,'rev-parse',ref).decode().strip()
assert not git(prod,'diff',ref,'--','lean')
sdk=a.lean.resolve()
version=subprocess.check_output([sdk,'--version'],text=True);assert 'f72c35' in version
built=prod/'lean/.lake/build/lib/lean'
assert (built/'Patchelf/Elf/StoredNeeded.olean').is_file()
packages=sorted((prod/'lean/.lake/packages').glob('*/.lake/build/lib/lean'))
env={k:v for k,v in os.environ.items() if k in ('PATH','HOME','TMPDIR','LANG','LC_ALL')}
env['LEAN_PATH']=os.pathsep.join(map(str,[imports,built,*packages]))
def check(*flags):
    r=subprocess.run([sdk,'-DwarningAsError=true','-DmaxHeartbeats=200000',*flags],
                     env=env,cwd=src,text=True,capture_output=True)
    if r.returncode or 'warning:' in r.stdout+r.stderr:raise RuntimeError(r.stdout+r.stderr)
    return r.stdout
prefix='research/production-cli-parity/path-insertion/validation/'
reuse={'DecodedFrame':prefix+'DecodedFrame.lean','FiniteValidation':prefix+'FiniteValidation.lean',
      'TypedDynamic':prefix+'TypedDynamic.lean','Reparse':'research/dynamic-path-window/insertion/placement/comparison/production-removal/Reparse.lean'}
order=[*reuse,'NeededHeaders','NeededDynamicPlan','NeededQuality','NeededAdmission','NeededAdmissionWitness','NeededSourceAdmissionMain']
sha=lambda data:hashlib.sha256(data).hexdigest()
rows={}
for name in order:
    data=git(repo,'show',ref+':'+reuse[name]) if name in reuse else (here/(name+'.lean')).read_bytes()
    file=src/(name+'.lean');file.write_bytes(data)
    obj=imports/(name+'.olean')
    check('-o',str(obj),file.name)
    audit=src/'Audit.lean'
    audit.write_text('import Lean\nimport '+name+'''
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `'''+name+''' | throwError "module missing"
  for (decl, _) in env.constants.toList do
    if env.getModuleIdxFor? decl == some idx then
      logInfo m!"OWNED {decl}"
      elabCommand (← `(#print axioms $(mkIdent decl)))
''')
    lines=check(audit.name)
    axs=sorted({x.strip() for group in re.findall(r'depends on axioms: \[([^]]+)\]',lines) for x in group.split(',')})
    assert lines.count('OWNED ') and set(axs)<={'Quot.sound','Classical.choice','propext'}
    rows[name]=dict(source_sha256=sha(data),olean_sha256=sha(obj.read_bytes()),physical=len(data.splitlines()),nonblank=sum(bool(x.strip()) for x in data.splitlines()),owned=lines.count('OWNED '),axioms=axs)
# Enumerate actual imports from the immutable production source. Lake/SDK dependencies are separate.
seen=set(); production={}
def walk(name,data):
    seen.add(name)
    for names in re.findall(rb'^(?:public )?import ([.A-Za-z0-9_ ]+)$',data,re.M):
        for dep in names.decode().split():
            if dep in seen:continue
            if dep in order: walk(dep,(src/(dep+'.lean')).read_bytes())
            elif dep.startswith('Patchelf'):
                path='lean/'+dep.replace('.','/')+'.lean';contents=git(repo,'show',ref+':'+path)
                production[dep]=dict(source_sha256=sha(contents),physical=len(contents.splitlines()),nonblank=sum(bool(x.strip()) for x in contents.splitlines()))
                walk(dep,contents)
walk(order[-1],(src/(order[-1]+'.lean')).read_bytes())
report=dict(production_ref=head,lean=version.strip(),research=rows,production=production,
  new={k:sum(rows[n][k] for n in rows if n not in reuse) for k in ('physical','nonblank','owned')},
  borrowed={k:sum(rows[n][k] for n in reuse) for k in ('physical','nonblank','owned')},
  parsed_import_closure={k:sum(x[k] for x in (*production.values(),*rows.values())) for k in ('physical','nonblank')})
(out/'verified.json').write_text(json.dumps(report,indent=2)+'\n')
print(out/'verified.json')
