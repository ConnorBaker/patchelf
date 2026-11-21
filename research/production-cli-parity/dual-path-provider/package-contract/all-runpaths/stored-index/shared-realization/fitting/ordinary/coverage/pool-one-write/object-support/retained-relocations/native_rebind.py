"""Rebuild the affected normal 698 mover closure using already authenticated research sources."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile

here = Path(__file__).resolve().parent
support = here.parent
prior = support/'complete-election'
receipt = json.loads((here/'results.json').read_text())
parent = json.loads(gzip.decompress((support/'bindings.json.gz').read_bytes()))
previous = json.loads((prior/'receipts.json').read_text())['compiled']
combined = parent | previous | receipt['compiled']
for n,direct in receipt['actualDirectCorrections'].items():
    combined[n]=combined[n]|{'direct':direct}
key = 'Patchelf.Elf.MappedPathSet'
def closure(n):
    return {n}.union(*(closure(i) for i in combined[n]['direct']))
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('sdk', type=Path)
parser.add_argument('lower',type=Path)
parser.add_argument('upper',type=Path)
parser.add_argument('--report',type=Path)
parser.add_argument('--cold-parent',action='store_true',help='verify the clean compiler interfaces for reconstructed sources')
parser.add_argument('--keep-work',type=Path,help='empty output directory reserved by a current borrower')
parser.add_argument('--cases',nargs='*',default=['z','zstd','strtab-alias','init-alias'],choices=list(receipt['cases']))
args = parser.parse_args()
sdk,lower,upper = (p.resolve() for p in (args.sdk,args.lower,args.upper))
cold=json.loads((here/'cold-facets.json').read_text()) if args.cold_parent else {}
temp = tempfile.TemporaryDirectory(prefix='retention-698-') if not args.keep_work else None
work = Path(temp.name) if temp else args.keep_work.resolve()
work.mkdir(parents=True,exist_ok=True)
assert not list(work.iterdir()), work
env = os.environ | {'LEAN_PATH':str(work), 'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
def run(*cmd):
    return sp.run(cmd,cwd=work,env=env,check=True,text=True,capture_output=True).stdout
def git(*args):
    return sp.check_output(['git','-C',here,*args])
def updated(n, s):
    if n==key:
        return git('show',receipt['product']+':lean/Patchelf/Elf/MappedPathSet.lean').decode()
    if n=='Schedule':
        first=s.index('theorem actual : withPlan ')
        last=s.index('end Patchelf.Elf.ClassView.MappedPathSet.PoolSource',first)
        return s[:first]+s[last:]
    if n=='Observer':
        first=s.index('theorem first_reached ')
        last=s.index('def readable ',first)
        return s[:first]+s[last:]
    if n=='SingleSource':
        s=s.replace('import Single\n','')
    return s.replace('Single.moveRawPool','Patchelf.Elf.ClassView.MappedPathSet.moveRawPool').replace(
        'Single.placement','Patchelf.Elf.ClassView.MappedPathSet.placement')
selection=closure('RetentionCases')|closure('RetainedChecked')
built=set()
logs={}
for n in sorted(selection-{'Single'}):
    fp=Path(*n.split('.'))
    prefix=lower if n in parent or n=='Patchelf.Elf.SourceInsertion.Relocations' else upper
    old=prefix/fp.with_suffix('.lean')
    target=work/fp.with_suffix('.lean')
    target.parent.mkdir(parents=True,exist_ok=True)
    assert sha(old)==combined[n]['sourceSHA'],(n,'source')
    for ext,h in combined[n]['facets'].items():
        assert sha((prefix/fp).with_suffix(ext))==cold.get(n,{}).get(ext,h),(n,ext)
    target.write_text(updated(n,old.read_text()))
    changed=key in closure(n)
    if not changed:
        assert sha(target)==sha(old)
        for ext in combined[n]['facets']:
            shutil.copyfile((prefix/fp).with_suffix(ext),(work/fp).with_suffix(ext))
        built.add(n)
    deps=sorted(d for d in combined[n]['direct'] if d!='Single')
    logs[n]={'sourceSHA':sha(target),'direct':deps,'physical':len(target.read_bytes().splitlines()),'rebuilt':changed}
while pending:=set(logs)-built:
    ready=[n for n in sorted(pending) if set(logs[n]['direct'])<=built]
    assert ready
    for n in ready:
        f=Path(*n.split('.')).with_suffix('.lean')
        deps=[str(Path(x).relative_to(work).with_suffix('')).replace('/','.') for x in run(sdk/'lean','--deps',str(f)).splitlines()
              if not Path(x).is_relative_to(sdk.parent)]
        assert sorted(deps)==sorted(logs[n]['direct']), (n,deps,logs[n]['direct'])
        result=sp.run([sdk/'lean','-DwarningAsError=true','-o',str(f.with_suffix('.olean')),str(f)],cwd=work,env=env,text=True,capture_output=True)
        if result.returncode:
            sys.stderr.write(result.stdout+result.stderr)
        result.check_returncode()
        logs[n]['facets']={ext:sha(work/f.with_suffix(ext)) for ext in combined[n]['facets']}
        built.add(n)
for n in logs:
    f=Path(*n.split('.')).with_suffix('.lean')
    deps=[str(Path(d).relative_to(work).with_suffix('')).replace('/','.') for d in run(sdk/'lean','--deps',str(f)).splitlines()
          if not Path(d).is_relative_to(sdk.parent)]
    assert sorted(deps)==logs[n]['direct'],(n,deps)
expected=(here/'native-bindings.json.gz').read_bytes()
native=json.loads((here/'native-results.json').read_text())
assert hashlib.sha256(expected).hexdigest()==native['bindingsSHA256']
assert logs==json.loads(gzip.decompress(expected)),[(n,'bindings') for n in logs if logs[n]!=json.loads(gzip.decompress(expected)).get(n)]
for n in ['RetainedMove','RetainedChecked']:
    print(run(sdk/'leanchecker',n),flush=True)
before=closure('RetainedMove')-{'Single'}
cost={'files':len(before),'physical':sum(logs[n]['physical'] for n in before),'imports':sum(len(logs[n]['direct']) for n in before)}
comparison=closure('RetainedChecked')-{'Single'}
checked={'files':len(comparison),'physical':sum(logs[n]['physical'] for n in comparison),'imports':sum(len(logs[n]['direct']) for n in comparison)}
print(cost,checked,flush=True)
owned=[n for n in logs if logs[n]['rebuilt']]+['NominalTransport','Patchelf.Elf.SourceInsertion.Relocations']
template=(support/'declared-roster/audit.lean.in').read_text()
(work/'Audit.lean').write_text(template.replace('IMPORTS','import RetentionCases\nimport RetainedChecked').replace('MODULES',json.dumps(owned)))
audit=run(sdk/'lean','-DwarningAsError=true','Audit.lean').strip()
assert audit==native['audit'],audit
print(audit,flush=True)
for f in ['z','zstd']:
    (work/f).write_bytes(gzip.decompress((support.parent/'native-69805713e/fixtures'/(f+'.gz')).read_bytes()))
run('python3','-B',str(here/'aliases.py'),'z','.')
cases={}
for n in args.cases:
    assert sha(work/n)==receipt['cases'][n]['src']
    cases[n]=run(sdk/'lean','--run','RetentionCases.lean',n).strip()
    assert cases[n]==receipt['cases'][n]['message'] and sha(work/(n+'.out'))==receipt['cases'][n]['out']
    print(cases[n],flush=True)
if args.report:
    args.report.write_text(json.dumps({'cost':cost,'checked':checked,'audit':audit,'cases':cases,'modules':logs},indent=2)+'\n')
