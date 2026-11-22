"""Compile the affected published product modules and replay the ordinary ASCII argv, cache, ZIP and option controls."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

here = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('repo', type=Path)
p.add_argument('sdk', type=Path, help='pinned bin/')
p.add_argument('ce630', type=Path, help='flat authentic sources and facets')
p.add_argument('validator', type=Path, help='authenticated e464 native')
p.add_argument('reference', type=Path, help='upstream comparison native')
p.add_argument('--compiled', type=Path, help='verify a completed, flat 3e473 compiler tier')
args = p.parse_args()
repo,sdk,lower,validator,ref = (x.resolve() for x in (args.repo,args.sdk,args.ce630,args.validator,args.reference))
known = json.loads((here/'frozen.json').read_bytes())
bindings = json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
digest = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
assert digest(sdk/'lean') == bindings['sdk']
assert digest(validator) == '33d4a35888d27970d12f9ffd7a2e17e07a7069be88ecb03d467db7f5e5263d53'
assert digest(ref) == '48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
def verify(f,meta):
    assert digest(f)==meta['source'], f
    for ext,h in meta['facets'].items():
        assert digest(f.with_suffix(ext))==h, (f,ext)
def link(f,g):
    g.parent.mkdir(parents=True,exist_ok=True)
    os.link(f,g) if f.stat().st_dev==g.parent.stat().st_dev else shutil.copyfile(f,g)
env = os.environ | {'PATH':str(sdk)+os.pathsep+os.environ['PATH'],'PYTHONDONTWRITEBYTECODE':'1'}
with tempfile.TemporaryDirectory(prefix='patchelf-existing-replay-') as raw:
    w=Path(raw);prefix=w/'final';prefix.mkdir()
    bare=w/'git';subprocess.run(['git','init','--quiet','--bare',bare],check=True)
    gitdir=Path(subprocess.check_output(['git','rev-parse','--path-format=absolute','--git-common-dir'],cwd=repo,text=True).strip())
    ge=env|{'GIT_ALTERNATE_OBJECT_DIRECTORIES':str(gitdir/'objects')}
    assert digest(here/'candidate.bundle')==known['bundleSHA']
    subprocess.run(['git','fetch','--quiet',here/'candidate.bundle','refs/patchelf-research/section-pool-'+known['test']],cwd=bare,env=ge,check=True)
    def git(*argv):
        return subprocess.check_output(['git',*argv],cwd=bare,env=ge)
    assert git('rev-parse',known['test']+'^').decode().strip()==known['product']
    assert git('rev-parse',known['product']+'^').decode().strip()==known['parent']
    assert git('rev-parse',known['product']+'^{tree}').decode().strip()==known['tree']
    (w/'version').write_bytes(git('show',known['product']+':version'))
    final=bindings['revisions'][known['product']]
    order=bindings['compilationOrder']
    for n,m in bindings['revisions'][known['parent']].items():
        stem=Path(*n.split('.'));part=stem.with_suffix('.lean');src=lower/part
        verify(src,m)
        if n.startswith('Patchelf.'):
            assert src.read_bytes()==git('show',known['parent']+':lean/'+str(part)), n
        dest=prefix/part;dest.parent.mkdir(parents=True,exist_ok=True)
        if args.compiled:
            source=args.compiled.resolve()/part;verify(source,final[n])
            for ext in ['.lean',*final[n]['facets']]:
                link(source.with_suffix(ext),dest.with_suffix(ext))
        elif n in order:
            dest.write_bytes(git('show',known['product']+':lean/'+str(part)))
        else:
            for ext in ['.lean',*m['facets']]:
                link(src.with_suffix(ext),dest.with_suffix(ext))
    env['LEAN_PATH']=str(prefix)
    if not args.compiled:
        for n in order:
            part=Path(*n.split('.')).with_suffix('.lean')
            subprocess.run([sdk/'lean','-DwarningAsError=true','-o',part.with_suffix('.olean'),part],cwd=prefix,env=env,check=True)
    for n,m in final.items():
        part=Path(*n.split('.')).with_suffix('.lean')
        verify(prefix/part,m)
        if n.startswith('Patchelf.'):
            assert (prefix/part).read_bytes()==git('show',known['product']+':lean/'+str(part)), n
    subprocess.run([sdk/'leanchecker','Patchelf.Main'],cwd=prefix,env=env,check=True)
    audit=subprocess.check_output([sdk/'lean','-DwarningAsError=true',here/'Audit.lean'],cwd=prefix,env=env,text=True)
    assert audit==(here/'audit.log').read_text()
    with tarfile.open(here/'fixtures.tar.gz') as a:
        a.extractall(w,filter='data')
    link(validator,w/'e464')
    normal=w/'normal'
    normal.write_text('#!/bin/sh\nexec "$SEMANTIC_LEAN" -DwarningAsError=true --run "$SEMANTIC_MAIN" "$@"\n')
    normal.chmod(0o755)
    env.update(SEMANTIC_LEAN=str(sdk/'lean'),SEMANTIC_MAIN=str(here/'MainOnly.lean'),PATCHELF_BIN=str(normal),PATCHELF_REFERENCE=str(ref))
    for chosen,src,receipt in [('final',prefix,'final'),('transport',lower,'previous')]:
        env['LEAN_PATH']=str(src)
        subprocess.run([sys.executable,here/'command.py',w,chosen],cwd=w,env=env,check=True)
        observed=json.loads((w/(chosen+'-full.json')).read_bytes())
        target=json.loads(gzip.decompress((here/(receipt+'.json.gz')).read_bytes()))
        assert [{k:v for k,v in r.items() if k!='wall'} for r in observed]==[{k:v for k,v in r.items() if k!='wall'} for r in target]
    env['LEAN_PATH']=str(prefix)
    subprocess.run([sys.executable,here/'flags-main.py',w],cwd=w,env=env,check=True)
    options=json.loads((w/'flags.json').read_text().replace(str(w),'WORK'))
    assert options==json.loads(gzip.decompress((here/'options.json.gz').read_bytes()))
    for name in ['cases/77-cli-rpath-main-shared-tail.sh','cases/59-cli-file-trailer.sh','cases/60-cli-mixed-trailer.sh','fixtures/page-tail/grow.py','fixtures/page-tail/dynamic.ld','fixtures/page-tail/probe.s']:
        path=w/'tests'/name;path.parent.mkdir(parents=True,exist_ok=True)
        path.write_bytes(git('show',known['test']+':lean/tests/'+name))
    for f in sorted((w/'tests/cases').iterdir()):
        subprocess.run(['sh',f],cwd=w,env=env,check=True)
    print('18 fresh-source bindings or authenticated final tier, 34 matched complete commands, 18 option commands, and 3 product shell cases passed')
