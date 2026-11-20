"""Replay two all-input equalities against the exact frozen source bodies."""
import argparse,hashlib,json,os,subprocess,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
for n in ('lake','imports','mathlib','original-choice','out'):p.add_argument('--'+n,type=Path,required=True)
a=p.parse_args();w=Path(tempfile.mkdtemp(prefix='old bodies ',dir=a.out.resolve()))
old=here.parent.parent/'eager-versym/EagerVersym.lean'
assert hashlib.sha256(old.read_bytes()).hexdigest()=='92f5d1968f90d7bd90f88815ff29a761f1159b272aad82fcc89733508a958750'
(w/'BeforeVersym.lean').write_text(old.read_text().replace('ElfDenotation.EagerVersym','ElfDenotation.BeforeVersym'))
body=a.original_choice.read_text().split('def set (src : Buffer) (text : Text) : Except String (SymbolRunpathChoice.Result src text) := ',1)[1].split('\nend ElfDenotation.RelocationNames')[0]
statement=(here/'SetDefault.lean').read_text();assert ('set src text = ('+body+') := rfl') in statement
env={k:v for k,v in os.environ.items() if k in ('HOME','LANG','LC_ALL','TMPDIR','PATH')};env['LEAN_PATH']=str(w)+':'+str(a.imports)
for n in ['BeforeVersym','EagerScheduleEq','SetDefault']:
    src=w/(n+'.lean')
    if n!='BeforeVersym':src.write_bytes((here/(n+'.lean')).read_bytes())
    r=subprocess.run([a.lake,'env','lean','-DmaxHeartbeats=200000','-R',str(w),'-o',w/(n+'.olean'),src],
                     cwd=a.mathlib,env=env,text=True,capture_output=True)
    assert not r.returncode and 'warning:' not in r.stdout+r.stderr,(n,r.stdout+r.stderr)
(w/'Audit.lean').write_text('import EagerScheduleEq\nimport SetDefault\n#print axioms ElfDenotation.EagerVersym.refactoring\n#print axioms ElfDenotation.RelocationNames.set_default_body\n')
r=subprocess.run([a.lake,'env','lean',w/'Audit.lean'],cwd=a.mathlib,env=env,text=True,capture_output=True,check=True)
assert 'sorryAx' not in r.stdout+r.stderr
(w/'comparison.json').write_text(json.dumps({'old_observer_sha256':hashlib.sha256(old.read_bytes()).hexdigest(),'old_set_source':hashlib.sha256(a.original_choice.read_bytes()).hexdigest(),'audit':r.stdout},indent=2)+'\n');print(w/'comparison.json')
