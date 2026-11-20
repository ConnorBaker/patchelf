"""Reproduce the finite symbol-count and split-owner controls against existing ELF readers."""
import argparse, hashlib, json, os, subprocess, tempfile
from pathlib import Path
from fixtures import fixtures, linked_names, runtime_name

p=argparse.ArgumentParser()
for n in ('lake','mathlib','imports','source','apt','out'):
    p.add_argument('--'+n,type=Path,required=True)
p.add_argument('--historic-imports',type=Path)
a=p.parse_args()
a.out.mkdir(exist_ok=True,parents=True)
work=Path(tempfile.mkdtemp(prefix='selector probes ',dir=a.out.resolve()))
here=Path(__file__).resolve().parent
src=a.apt.read_bytes()
sha=lambda b: hashlib.sha256(b).hexdigest()
assert sha(src)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
env={k:v for k,v in os.environ.items() if k in ('PATH','HOME','LANG','LC_ALL','TMPDIR')}
def run(mod,args,imports):
    env['LEAN_PATH']=str(imports.resolve())
    return subprocess.run([a.lake.resolve(),'env','lean','-DwarningAsError=true','--run',mod,*map(str,args)],
                          cwd=a.mathlib.resolve(),env=env,capture_output=True,text=True,check=True).stdout
results={}
for name,b in fixtures(src).items():
    if name not in ('pristine','short-count','split-owner','split-link'): continue
    file=work/(name+'.elf');file.write_bytes(b);target=work/(name+' output.elf')
    results[name]=dict(input_sha256=sha(b),runtime_name3=runtime_name(b,3),section_names=linked_names(b))
    answers=run(here/'ProbeExisting.lean',[file],a.imports).replace(str(file)+' ','')
    results[name]['existing']=answers.splitlines()
    if name in ('pristine','short-count'): assert answers.splitlines()==['shared ok','hash ok','boundary ok']
    else: assert 'hash error' in answers and 'boundary error' in answers
    if name!='pristine':
        hit=run(a.source.resolve()/'RunpathChoiceMain.lean',['set',file,target,'$ORIGIN/lib'],a.imports)
        assert hit.strip().endswith('.fresh')
        new=target.read_bytes();assert linked_names(new)==linked_names(b)
        assert runtime_name(b,3)=='' and runtime_name(new,3)=='$ORIGIN/lib'.encode().hex()
        results[name].update(weak_choice_sha256=sha(new),target_runtime_name3=runtime_name(new,3))
        if name=='short-count' and a.historic_imports:
            output=run(here/'RelocationPrefix.lean',[file,target],a.historic_imports)
            output=output.replace(str(file),'input').replace(str(target),'output')
            assert output.count('raw-symbol=3 relocation-type=1026')==2
            assert output.count('relocation symbol index exceeds captured symbol count')==2
            results[name]['historic_relocation']=output.splitlines()
    assert file.read_bytes()==b
receipt=work/'report.json';receipt.write_text(json.dumps(results,indent=2)+'\n')
print(receipt)
