"""Rebuild the source forecast and exercise mapped ELF64 symbol counts on a bound flat parent."""
import argparse
import ctypes
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('sdk', type=Path)
parser.add_argument('parent', type=Path, help='authenticated flat object-support 83-module prefix')
parser.add_argument('--cases', nargs='*', type=Path, default=[])
args = parser.parse_args()
sdk, parent = args.sdk.resolve(), args.parent.resolve()
cases = [p.resolve() for p in args.cases]
digest = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
lower = json.loads(gzip.decompress((here.parent/'bindings.json.gz').read_bytes()))
upper = json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
for mod, r in lower.items():
    path = parent.joinpath(*mod.split('.'))
    assert digest(path.with_suffix('.lean')) == r['sourceSHA'], mod
    for ext, h in r['facets'].items():
        assert digest(path.with_suffix(ext)) == h, (mod, ext)
with tempfile.TemporaryDirectory(prefix='mapped-role-read-') as tmp:
    d = Path(tmp)
    env = os.environ | {'LEAN_PATH':os.pathsep.join(map(str,(d,parent))), 'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
    def run(cmd, **overrides):
        return subprocess.run(cmd, cwd=d, env=env, check=True, **overrides)
    for n in ['NameCore','SourceRoleView','Acquire','SparseFile','FreshSource','CasesCounts','Counter']:
        path = d/(n+'.lean')
        if n=='NameCore':
            path.write_bytes(subprocess.check_output(['git','cat-file','blob','024f7084541c462fd61d0252bd7b1b27f57e87ce'], cwd=here))
        else:
            origin = here.parent/'declared-roster' if n=='SourceRoleView' else here
            shutil.copyfile(origin/path.name,path)
        r = upper[n]
        assert digest(path)==r['sourceSHA'], n
        deps = run([sdk/'lean','--deps',path.name],capture_output=True,text=True).stdout.splitlines()
        actual = [str(Path(a).relative_to(root).with_suffix('')).replace('/','.') for a in deps
                  for root in (d,parent) if Path(a).is_relative_to(root)]
        assert actual==r['direct'], (n,actual,r['direct'])
        run([sdk/'lean','-DwarningAsError=true','-o',n+'.olean',path.name])
        assert digest(d/(n+'.olean')) == r['facets']['.olean'], n
    run([sdk/'leanchecker','--fresh','FreshSource'])
    run([sys.executable,here/'counter.py',d])
    for name in ['symbol.so','short.so']:
        assert ctypes.c_int.in_dll(ctypes.CDLL(str(d/name)),'enrolled_word').value==37
    results=run([sdk/'lean','--run','Counter.lean','symbol.so','short.so'],text=True,capture_output=True).stdout
    assert results.splitlines()==['symbol.so: (2, 2, some 2, [1], [1])','short.so: (1, 2, some 2, [1], [])']
    print(results,end='')
    if cases:
        run([sdk/'lean','--run','CasesCounts.lean',*cases])
