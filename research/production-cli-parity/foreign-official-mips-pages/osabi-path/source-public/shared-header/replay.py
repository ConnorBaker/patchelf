"""Materialize the two actual terminals once, accepting only hash-matched donor facets."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

p = argparse.ArgumentParser()
p.add_argument('--repo', type=Path, required=True)
p.add_argument('--sdk', type=Path, required=True, help='Lean 4.29.1 bin directory')
p.add_argument('--tier', type=Path, action='append', default=[], help='optional verified facet donor')
a = p.parse_args()
repo, sdk = a.repo.resolve(), a.sdk.resolve()
tiers = [t.resolve() for t in a.tier]
here = Path(__file__).resolve().parent
base = here.parents[1]
joint = base/'source-public/joint-main'
x86 = base/'nonmips/composed-i386/projected-relocations'
def git(*args):
    return subprocess.check_output(['git', '-C', repo, *args])
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
def records(p):
    return json.loads(gzip.decompress(p.read_bytes()))
assert 'f72c35b3f637c8c6571d353742168ab66cc22c00' in subprocess.check_output([sdk/'lean','--version'],text=True)
# Use the selected d9 reproducible source resolver, including its vendored lean4-cli source.
code = (joint/'replay.py').read_text()
space = {'__file__': str(joint/'replay.py')}
save = sys.argv
sys.argv = ['replay', '--repo', str(repo), '--sdk', str(sdk.parent)]
exec(code.split('with tempfile.TemporaryDirectory')[0], space)
sys.argv = save
original, routes = space['source'], space['routes']
xold = runpy.run_path(str(x86/'replay.py'))['OLD']
graph = records(here/'joined.json.gz')

with tempfile.TemporaryDirectory() as name:
    w = Path(name); src = w/'src'; lib = w/'lib'; src.mkdir(); lib.mkdir()
    (w/'version').write_bytes(git('show','d9e9a3d88:version'))
    env = {**os.environ,'LEAN_PATH':str(lib),'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
    def run(args):
        subprocess.run(args,cwd=src,env=env,check=True)
    def file(n,ext,root=src):
        return root/Path(*n.split('.')).with_suffix(ext)
    def original_code(n):
        if n=='HeaderByte': return (here/'HeaderByte.lean').read_bytes()
        if n=='SinglePermit': return (base/'retained/header-licensor/SinglePermit.lean').read_bytes()
        if n in routes: return original(n)
        if n in xold: return git('cat-file','blob',xold[n])
        return (x86/'source'/(n+'.lean')).read_bytes()
    for n in graph:
        f=file(n,'.lean');f.parent.mkdir(exist_ok=True,parents=True);f.write_bytes(original_code(n))
    run(['patch','-s','-p0','-i',here/'source.patch'])
    done=set()
    def compile_module(n):
        if n in done:return
        r=graph[n]; f=file(n,'.lean');o=file(n,'.olean',lib);o.parent.mkdir(exist_ok=True,parents=True)
        assert sha(f)==r['source'],n
        for dep in r['direct']: compile_module(dep)
        got={}
        for line in subprocess.check_output([sdk/'lean','--deps',f],cwd=src,env=env,text=True).splitlines():
            z=Path(line)
            if z.is_relative_to(lib):got['.'.join(z.relative_to(lib).with_suffix('').parts)]=sha(z)
        assert got==r['direct'],n
        facets={'.olean':r['artifact'],**r['facets']}
        donor=next((t for t in tiers if all(file(n,e,t).is_file() and sha(file(n,e,t))==h for e,h in facets.items())),None)
        if donor:
            for e in facets: shutil.copyfile(file(n,e,donor),file(n,e,lib))
        else: run([sdk/'lean','-s','131072','--root',src,'-DwarningAsError=true','-o',o,f])
        assert all(sha(file(n,e,lib))==h for e,h in facets.items()), n
        done.add(n)
    for root in ('GroupFile','HeaderOnly'):
        compile_module(root);run([sdk/'leanchecker',root])
    assert done==set(graph)
    for n in ('HeaderPermit','Choice','Conservative'):
        f=file(n,'.lean')
        if n=='HeaderPermit': f.write_bytes(original(n))
        elif n=='Choice': shutil.copyfile(here/'Choice.lean',f)
        else:
            old=original('GroupSource').decode()
            step=old[old.index('def source ('):old.index('end OsAbiCheck')].replace('def source (','def priorSource (',1)
            old=original('GroupFile').decode()
            end=old[old.index('def verifiedFile ('):old.index('/-- Applicability')].replace('def verifiedFile (','def priorVerifiedFile (',1).replace('let r ← source src','let r ← priorSource src')
            f.write_text('import GroupFile\nimport Choice\nopen Patchelf Elf ClassView StoredNeeded CLI\nnamespace OsAbiCheck\nset_option maxHeartbeats 1000000\nattribute [local irreducible] Format.field\n'+step+end+'\n'+(here/'Conservative.proof').read_text())
        run([sdk/'lean','-s','131072','-DwarningAsError=true','-o',file(n,'.olean',lib),f])
    run([sdk/'leanchecker','Conservative'])
    old_permit=original_code('SinglePermit').decode().replace('import HeaderResource','import SinglePermit').replace('OsAbiCheck.SinglePermit','OsAbiCheck.PriorSinglePermit')
    f=src/'ProfileEq.lean'
    f.write_text(old_permit+'\n'+(here/'ProfileEq.proof').read_text())
    run([sdk/'lean','-DwarningAsError=true','-o',lib/'ProfileEq.olean',f])
    run([sdk/'leanchecker','ProfileEq'])
    subprocess.run([sys.executable,here/'controls.py',base,w,sdk],check=True)
    (w/'i386').write_bytes(git('show','2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386'))
    log=subprocess.check_output([sdk/'lean','--run',x86/'source/HeaderCases.lean',w/'i386'],env=env)
    assert log==b'header 0: true\nheader 3: true\nheader 9: false\n'
    print('197-node union rechecked. Original success inclusion and all file cases passed.')
