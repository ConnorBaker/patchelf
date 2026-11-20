"""Contrast the runtime, section-linked and name-selected ELF string tables."""
import ast
import argparse
import hashlib
import json
import os
import re
import struct
import subprocess
import tempfile
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
for key in ['fixture','exe','readelf','named-work','inspector']:
    p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args()
f,exe,reader,named,inspector=(i.resolve() for i in vars(a).values())
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def run(*argv,world=None):
    env={'LC_ALL':'C','PATH':os.defpath}
    if world:
        env.update(LD_BIND_NOW='1',LD_LIBRARY_PATH=str(world))
    r=subprocess.run(argv,capture_output=True,env=env,timeout=10)
    return r.returncode,r.stdout.decode(),r.stderr.decode()
def observations(path):
    dynamic=run(reader,'-Wd',path)
    versions=run(reader,'-WV',path)
    assert dynamic[0]==versions[0]==0
    return dict(needed=re.findall(r'\(NEEDED\).*?\[(.*?)\]',dynamic[1]),
                filenames=re.findall(r'File: (\S+)',versions[1]),
                auxiliary=re.findall(r'Name: (\S+)  Flags: (\S+)  Version: (\d+)',versions[1]))
assert sha(inspector)=='b61fba090d8180793e1004d2d59abb92d2dcf0e123e40e93a4762f75b8d294f6'
scope={'struct':struct}
nodes=[n for n in ast.parse(inspector.read_bytes()).body if isinstance(n,ast.FunctionDef) and n.name in ('inspect','u16','u64')]
exec(compile(ast.Module(nodes,[]),'pinned numeric ELF inspector','exec'),scope)
def numeric(path):
    d=scope['inspect'](path.read_bytes())[0]
    return {k:d[k] for k in ('needed','runtime','section')}
report=dict(exe=sha(exe),readelf=sha(reader),source=sha(f/'split-consumer'),cases={})
src=(f/'split-consumer').read_bytes()
assert hashlib.sha256(src).hexdigest()=='345d785492630460430b0d23e023ef6c83540c7a02347bd78c0e8cddcbe9bd35'
source_names=['libalpha.so','libbeta.so','libc.so.6']
with tempfile.TemporaryDirectory(prefix='split-selector-') as out_dir:
    out_dir=Path(out_dir)
    for kind in ['split','duplicate','exchanged-names','small-named-pool']:
        data=bytearray(src)
        sht=struct.unpack_from('<Q',data,40)[0]
        if kind=='duplicate':
            data[sht+64:sht+68]=data[sht+64*5:sht+64*5+4]
        if kind=='exchanged-names':
            first,second=sht+64*5,sht+64*24
            data[first:first+4],data[second:second+4]=data[second:second+4],data[first:first+4]
        if kind=='small-named-pool':
            data[:]=(named/'before').read_bytes()
        file=out_dir/kind
        file.write_bytes(data)
        file.chmod(0o755)
        before=observations(file)
        numeric_before=numeric(file)
        assert numeric_before['needed']==source_names
        if kind=='small-named-pool':
            assert before['needed']!=source_names
        else:
            assert before['needed']==before['filenames']==source_names
        assert run(file,world=f/'original')[0]==0
        short='2.34' if kind=='small-named-pool' else 'alpha.so'
        dest=file.with_suffix('.out')
        assert not dest.exists()
        status,_,error=run(exe,'--replace-needed','libalpha.so',short,'--output',dest,file)
        print_rc,_,diagnostic=run(exe,'--print-needed',file)
        rec=dict(source=sha(file),cli_print=print_rc,print_diagnostic=diagnostic.strip(),
                 cli_replace=status,diagnostic=error.strip(),published=dest.exists(),source_readelf=before,source_numeric=numeric_before,
                 source_native_original=0)
        report['cases'][kind]=rec
        if kind in ('split','exchanged-names'):
            assert status==0 and dest.exists()
        else:
            assert status==1 and not dest.exists()
            assert ('dynamicWellFormedFailed' if kind=='small-named-pool' else 'namesNotUnique') in error
        if kind=='duplicate':continue
        observed=named/'after' if kind=='small-named-pool' else dest
        after=observations(observed)
        numeric_after=numeric(observed)
        desired=[short,*source_names[1:]]
        assert numeric_after['needed']==desired
        for key in ('section','runtime'):
            assert [r['filename'] for r in numeric_after[key]]==desired
            assert [r['aux'] for r in numeric_after[key]]==[r['aux'] for r in numeric_before[key]]
        if kind!='small-named-pool':
            assert after['needed']==after['filenames']==desired and after['auxiliary']==before['auxiliary']

        world=named/'new-provider' if kind=='small-named-pool' else f/'suffix'
        native=[run(file,world=world)[0],run(observed,world=f/'original')[0],run(observed,world=world)[0]]
        assert native==[127,127,0],native
        rec.update(output=sha(observed),target_readelf=after,target_numeric=numeric_after,native_before_newworld=native[0],
                   native_after_oldworld=native[1],native_after_newworld=native[2])
print(json.dumps(report,indent=2))
