"""Use the same product interfaces for historical and shared publication, trace and placement clients."""
import json
import os
import shutil
import subprocess as sp
import sys
from pathlib import Path

repo,sdk,work,lower,trial=map(Path,sys.argv[1:])
old=work.parent/'old';old.mkdir()
here=trial.parent.parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(here))
from graph import graph
def run(folder,*args,**kwargs):
    return sp.run(args,cwd=folder,env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],
        'LEAN_PATH':str(folder)+':'+str(lower)},capture_output=True,check=True,**kwargs)
def build(folder,modules):
    for n in modules:
        run(folder,sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean')
def blob(pin,rel):
    return sp.check_output(['git','-C',repo,'show',pin+':'+str(rel.relative_to(repo))])
for f in ['RowEdit','SourceAction','Package','Stored','Decode','Apply']:
    shutil.copyfile(work/(f+'.lean'),old/(f+'.lean'))
# Restore the prior bare file exactly before inverting the constructor patch.
def bare(folder):
    f=folder/'Stored.lean'
    f.write_text(f.read_text().split('#print axioms PackageRpath.Stored.fromOriginal')[0]+
                 '#print axioms PackageRpath.Stored.fromOriginal\n')
bare(old)
for f in ['Selected','Runtime','Qualify','Election']:
    for file in work.glob(f+'.*'):
        shutil.copyfile(file,old/file.name)
run(old,'patch','-s','-R','-p1','-i',trial/'shared.patch')
run(work,'patch','-s','-p1','-i',trial/'decode.patch')
shutil.copyfile(here/'wire-validity/Certified.lean',work/'TagWire.lean')
run(work,'patch','-s','-p1','-i',trial/'tag-wire.patch')
for n in ['ApplyFile','TagFile','StoredFile']:
    shutil.copyfile(trial/(n+'.lean'),work/(n+'.lean'))
for folder in (work,old):
    (folder/'TagApply.lean').write_bytes(blob('83a98b768',here/'Apply.lean'))
for n in ['Retained','Count','Comparison']:
    path={'Retained':here/'retained-reads/Retained.lean','Count':here/'Count.lean','Comparison':trial/'Comparison.lean'}[n]
    shutil.copyfile(path,work/(n+'.lean'))
all_roots=['Certified','TagWire','Retained','Count','TagFile','StoredFile','Decode','Comparison']
build(work,['Decode','Retained','Count','Comparison','TagWire','ApplyFile','TagFile','StoredFile'])
run(work,sdk/'leanchecker','TagWire')
assert graph(all_roots,sdk,work,lower)==json.loads((trial/'all.json').read_text())
tag_driver=(here/'wire-validity/Run.lean').read_text().replace('import Certified','import TagWire')
(work/'TagWireRun.lean').write_text(tag_driver)
dsos=work.parent/'dsos'
run(work,sdk/'lean','--run','TagWireRun.lean',dsos/'control','$ORIGIN',dsos/'tag-wire')
bare(work)
build(old,['Decode','SourceAction','Package','RowEdit','Stored','Apply','TagApply'])
build(work,['Stored','Decode','Retained','Count','Comparison','Apply','TagApply','ApplyFile','TagFile','StoredFile'])
for n in ['Package','Stored','Decode','Retained','Count','Comparison']:
    run(work,sdk/'leanchecker',n)
roots=['Stored','Package','Decode','Comparison','Retained','Count']
# Bare joint.json also records a separate matching-source 912 lower. Here the
# compiler uses the previously verified 027b wire interfaces throughout.
expected=json.loads((trial/'joint.json').read_text())
wire=json.loads((trial/'all.json').read_text())
for n,row in expected.items():
    if n.startswith('Patchelf.'):
        assert all(row[k]==wire[n][k] for k in ('source','deps','lines'))
        row['olean']=wire[n]['olean']
actual=graph(roots,sdk,work,lower)
assert actual==expected, {n:[k for k in expected[n] if actual[n][k]!=expected[n][k]] for n in expected if actual[n]!=expected[n]}
# Bind the historical comparison definitions to their actual two sources.
cmp=(trial/'Comparison.lean').read_text()
original=(old/'RowEdit.lean').read_text();assert original[original.index('def place'):original.index('def readRow')] in cmp
original=(old/'Stored.lean').read_text();assert original[original.index('def plan ('):original.index('abbrev Enabled')] in cmp
cases=run(work,sys.executable,trial/'cases.py',sdk,old,work,lower,here/'stored-index/retained-index')
assert json.loads(cases.stdout)==json.loads((trial/'cases.json').read_text())
regular=run(work,sys.executable,here/'stored-index/cases.py',sdk,work/'Apply.lean')
assert json.loads(regular.stdout)==json.loads((here/'stored-index/results.json').read_text())
publication=run(work,sys.executable,trial/'publication.py',sdk,old,work,lower,here/'independent-readers')
assert json.loads(publication.stdout)==json.loads((trial/'publication.json').read_text())
