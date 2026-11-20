"""Build the source-indexed SONAME proof and re-run the original ten ordinary commands on a joined tree."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile

p = argparse.ArgumentParser(description=__doc__)
for name in ('production','baseline','sdk','arm','s390x','out'):
    p.add_argument('--'+name,type=Path,required=True)
a=p.parse_args()
a.out.mkdir(); work=a.out.resolve()
sdk=a.sdk.resolve()/'bin/lean'
product=a.production.resolve()
common=a.baseline.resolve()
here=Path(__file__).resolve().parent
commit=subprocess.check_output(['git','-C',product,'rev-parse','HEAD'],text=True).strip()
cuts={'313be1f31aa5cbd9b889585994e48b54673d4660':'313','5a9d5f6e8eea925ddaced6549e7dd75f4f1e4821':'5a'}
cut=cuts[commit]
record=json.loads((here/cut/'bindings.json').read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
editor=product/'lean/.lake/build/bin/patchelf'
assert sha(editor.read_bytes())==record['native']
controls=json.loads((common/'controls.json').read_text())
bases={k:getattr(a,k).read_bytes() for k in ('arm','s390x')}
assert all(sha(data)==controls[k]['source'] for k,data in bases.items())
lib=product/'lean/.lake/build/lib/lean'
cli=product/'lean/.lake/packages/Cli/.lake/build/lib/lean'
obj=work/'olean';obj.mkdir()
for src in lib.rglob('*'):
    dest=obj/src.relative_to(lib)
    if src.is_dir():dest.mkdir(exist_ok=True)
    else:dest.symlink_to(src)
env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,(obj,cli))))
source_index=json.loads((common/'source-index.json').read_text())
archive=next(common.parents[2].rglob('original-occurrence-success-136/sources.tar.gz'))
with tarfile.open(archive) as tar:
    for module,h in source_index.items():
        name=module+'.lean'
        overrides=[here/cut/'soname'/name,here/'313/soname'/name]
        original=common/'sources'/name
        data=original.read_bytes() if original.exists() else tar.extractfile(name).read()
        assert sha(data)==h,module
        override=next((x for x in overrides if x.is_file()),None)
        if override:data=override.read_bytes()
        path=work/name;path.parent.mkdir(exist_ok=True,parents=True);path.write_bytes(data)
        subprocess.run([sdk,'-j1','-DwarningAsError=true','-o',obj/(module+'.olean'),path],cwd=work,env=env,check=True)
rows=[]
for key,case in controls.items():
    src=work/(key+' input.so');dst=work/(key+' output.so')
    data=bytearray(bases[case['base']][:case['length']]);data.extend(bytes(case['length']-len(data)))
    for off,patch in case['changes']:
        value=bytes.fromhex(patch);data[off:off+len(value)]=value
    assert sha(data)==case['source']
    src.write_bytes(data)
    subprocess.run([editor,'--set-soname',case['request'],'--output',dst,src],check=True)
    assert sha(src.read_bytes())==case['source'] and sha(dst.read_bytes())==case['output']
    rows.append('\t'.join(map(str,(key,src,case['extent'],case['request'],dst))))
cases=work/'cases.tsv';cases.write_text('\n'.join(rows)+'\n')
actual=subprocess.check_output([sdk,common/'Eval.lean'],cwd=work,env=dict(env,SONAME_CASES=str(cases)),text=True)
assert actual==(common/'expected.tsv').read_text()
print(actual,end='')
