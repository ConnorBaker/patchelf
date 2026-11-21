"""Exercise exact frozen product readers and ordinary command on a counted MIPS installation."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from cases import cases
from overlap import lift

p = argparse.ArgumentParser(description=__doc__)
for key in ['sdk','lib','editor','qemu','sysroot']:
    p.add_argument('--'+key, required=True, type=Path)
cfg = p.parse_args()
sdk,lib,editor,qemu,sysroot = (v.resolve() for v in vars(cfg).values())
here=Path(__file__).resolve().parent
repo=Path(subprocess.check_output(['git','rev-parse','--show-toplevel'],cwd=here,text=True).strip())
git=lambda r:subprocess.check_output(['git','show',r],cwd=repo)
sha=lambda b:hashlib.sha256(b).hexdigest()
records=json.loads(gzip.decompress((here.parent/'bindings.json.gz').read_bytes()))['records']
seen=set()
def verify(n):
    if n in seen:return
    seen.add(n)
    row=records[n]
    path=Path(*n.split('.'))
    assert sha((lib/path.with_suffix('.olean')).read_bytes())==row['olean'], n
    assert sha(git('f1764a1f:lean/'+str(path.with_suffix('.lean'))))==row['source'], n
    for dep in row['direct']:
        assert row['imports'][dep]==records[dep]['olean'], (n,dep)
        verify(dep)
for n in ['Patchelf.Elf.ClassCacheNotes','Patchelf.Elf.ClassPlacement']:verify(n)
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp)
    b=gzip.decompress(git('471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/source.gz'))
    (d/'source').write_bytes(b)
    env=dict(os.environ, PATH=str(sdk)+':'+os.environ['PATH'], LEAN_PATH=os.pathsep.join([str(d),str(lib)]),PYTHONDONTWRITEBYTECODE='1')
    def run(*args):return subprocess.check_output(list(map(str,args)),cwd=d,env=env)
    shutil.copy(here/'Names.lean',d/'Names.lean')
    run(sdk/'lean','-DwarningAsError=true','-o','Names.olean','Names.lean')
    run(sdk/'leanchecker','Names')
    raw=run('python3',here/'public.py',d,repo,editor,qemu,sysroot,sdk/'lean',lib,here/'Grow.lean')
    assert json.loads(raw)==json.loads((here/'result.json').read_text())
    assert run(sdk/'lean','-DwarningAsError=true','--run',here/'Observe.lean',*(n for n,_ in cases(b)))==(here/'observe.log').read_bytes()
    assert list(lift(d))==[('overlap-zero',(0,0)),('overlap-live',(108,0))]
    ws=['overlap-zero.witness','overlap-live.witness']
    outputs=[f'shadow-{k}{ext}' for k in ('equal','different','suffix') for ext in ('','.direct')]
    assert run(sdk/'lean','-DwarningAsError=true','--run',here/'Read.lean',*outputs,*ws)==(here/'roles.log').read_bytes()
    watches=[f'overlap-{k}{suffix}' for k in ('zero','live') for suffix in ('','.witness')]
    assert run(sdk/'lean','-DwarningAsError=true','--run',here/'Watch.lean',*watches)==(here/'watch.log').read_bytes()
    for w in ws:
        f=d/w; f.chmod(0o755)
        assert subprocess.run([qemu,'-L',d/'root','-E','LD_LIBRARY_PATH='+str(d/'lib'),f],capture_output=True).returncode==46
    print('12 source/command cases, 3 direct outputs and 2 retained-byte comparisons matched')
