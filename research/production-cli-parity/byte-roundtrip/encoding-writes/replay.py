"""Rebuild the source-to-byte law or audit an existing complete normal product and public library."""
import argparse
import functools
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

sys.dont_write_bytecode = True
from equations import previous

HERE = Path(__file__).resolve().parent
BASE = 'ad5f4ea96c8679ba6a978bda009c366d1b708d87'
PRODUCT = 'ebde669f86731d8f5665eefb6d25d63040383893'
PLACEMENT = 'research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/shared-placement/native-ad5f'
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--repo', type=Path, required=True)
p.add_argument('--sdk-bin', type=Path, required=True)
p.add_argument('--verified', type=Path, help='Optional complete 155-module candidate product plus library')
a=p.parse_args()
repo, sdk = a.repo.resolve(), a.sdk_bin.resolve()

def git(spec):
    return subprocess.check_output(['git','-C',repo,'show',spec])

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

d=json.load(gzip.open(HERE/'bindings.json.gz'))

@functools.cache
def closure(m):
    return {m}.union(*(closure(n) for n in d[m]['direct']))

with tempfile.TemporaryDirectory(prefix='patchelf-encoding-writes-') as temp:
    t=Path(temp);lib=t/'lib';lib.mkdir()
    env=dict(os.environ,LEAN_PATH=str(lib),PATH=str(sdk)+os.pathsep+os.environ['PATH'])
    def run(args,**kw):
        return subprocess.run(args,cwd=lib,env=env,check=True,**kw)
    ready=set()
    def bind(m):
        if m in ready:return
        rec=d[m]
        for n in rec['direct']:bind(n)
        stem=Path(*m.split('.'));src=stem.with_suffix('.lean')
        (lib/src.parent).mkdir(parents=True,exist_ok=True)
        if a.verified:
            for ext,h in {'.lean':rec['source'],'.olean':rec['artifact'],**rec['facets']}.items():
                f=a.verified.resolve()/stem.with_suffix(ext)
                assert sha(f)==h,(m,ext)
                try:os.link(f.resolve(strict=True),lib/stem.with_suffix(ext))
                except OSError:shutil.copyfile(f,lib/stem.with_suffix(ext))
        else:
            (lib/src).write_bytes(git(PRODUCT+':lean/'+str(src)))
            assert sha(lib/src)==rec['source'],m
            run([sdk/'lean','-s','131072','-DwarningAsError=true','-o',src.with_suffix('.olean'),src])
        actual=run([sdk/'lean','--deps',src],capture_output=True,text=True).stdout
        edges={'.'.join(x.relative_to(lib).with_suffix('').parts):sha(x) for x in map(Path,actual.splitlines()) if x.is_relative_to(lib)}
        assert set(edges)==set(rec['direct']),m
        if a.verified:assert edges==rec['direct'],m
        ready.add(m)
    wants=d if a.verified else closure('Patchelf.Elf.ByteRoundtrip')
    for m in sorted(wants):bind(m)
    print(f'bound {len(ready)} project sources and {sum(len(d[m]["direct"]) for m in ready)} direct imports',flush=True)
    (lib/'Before.lean').write_text(previous(*[git(BASE+':lean/Patchelf/Elf/'+n+'.lean').decode() for n in ('Splice','Encoder')]))
    run([sdk/'lean','-DwarningAsError=true','-o','Before.olean','Before.lean'])
    assert 'sorryAx' not in run([sdk/'lean','-DwarningAsError=true','Before.lean'],capture_output=True,text=True).stdout
    roots=['Before','Patchelf.Elf.ByteRoundtrip','Patchelf.Elf.Encoder']
    if a.verified:
        roots+=['Patchelf.Main','Patchelf']
        shutil.copyfile(HERE/'Binders.lean',lib/'Binders.lean')
        run([sdk/'lean','-DwarningAsError=true','Binders.lean'])
    run([sdk/'leanchecker',*roots])
    fixture=t/'source.elf';fixture.write_bytes(git('2b4b49d3:tests/no-rpath-prebuild/no-rpath-amd64'))
    checks=run([sdk/'lean','--run',HERE/'Observe.lean',fixture],capture_output=True).stdout
    assert checks==(HERE/'observations.log').read_bytes()
    donor='1714d8bd5:'+PLACEMENT+'/'
    enc=t/'Encoded.lean';enc.write_bytes(git(donor+'Encoded.lean'))
    out=t/'files';out.mkdir()
    run([sdk/'lean','--run',enc,fixture,out])
    for line in git(donor+'encoded.sha256').decode().splitlines():
        digest,name=line.split()
        assert sha(out/name)==digest,name
    print('Exact old whole-buffer law, kernel checks, 21 observed bytes and 8 prior encoded files passed.')
