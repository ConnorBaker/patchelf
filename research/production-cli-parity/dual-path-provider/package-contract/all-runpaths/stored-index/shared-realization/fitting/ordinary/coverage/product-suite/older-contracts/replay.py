"""Replay on an existing source/compiled-facet directory from the 0739 normal Lake build."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tarfile
import tempfile

here = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('repo', type=Path)
p.add_argument('lower', type=Path, help='Flat product/Cli sources and compiled facets')
p.add_argument('sdk', type=Path, help='Lean toolchain bin directory')
p.add_argument('--guarded-lower', type=Path, help='Also rebind against the 779d guarded normal prefix')
args = p.parse_args()
repo, lower, sdk = [v.resolve() for v in (args.repo, args.lower, args.sdk)]
hist = repo/'research/production-cli-parity/cli-completeness-5df/effective-nodeflib-laws/shared-command/joined-027bebb8545b'
features = repo/'research/production-cli-parity/dual-path-provider/interpreter-publication/selected-feature-replay'
before = '027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6'
after = '0739ebec9b03edebe37402f293ebdbf21099fbef'
sha = lambda b: hashlib.sha256(b).hexdigest()
records = json.load(gzip.open(hist/'lower.json.gz'))
for n,r in records.items():
    mod = Path(*n.split('.'))
    src = (lower/mod.with_suffix('.lean')).read_bytes()
    if n.startswith('Patchelf'):
        assert src == sp.check_output(['git','-C',repo,'show',after+':lean/'+str(mod.with_suffix('.lean'))])
    else:
        assert sha(src) == r['source']
    r['source'] = sha(src)
    r['facets'] = {e: sha((lower/mod.with_suffix(e)).read_bytes()) for e in r['facets']}
for r in records.values():
    r['direct'] = {n:records[n]['facets']['.olean'] for n in r['direct']}
old = sp.check_output(['git','-C',repo,'show',before+':lean/Patchelf/Elf/MappedPathSet.lean']).decode()
leaf = (here/'DefaultCleanup.lean').read_text()
for name, successor, start in [('cleanup','finish','originalCleanup'),('finish',None,'originalFinish')]:
    body = old.split('\ndef '+name+' ',1)[1]
    body = body.split('\ndef '+successor+' ',1)[0] if successor else body.split('\n/--',1)[0].replace('(cleanup src','(originalCleanup src')
    assert 'def '+start+' '+body in leaf
with tempfile.TemporaryDirectory(prefix='force-contracts-') as t:
    d = Path(t)
    (d/'lower').symlink_to(lower, target_is_directory=True)
    (d/'historical').write_text(str(hist))
    (d/'DefaultCleanup.lean').write_text(leaf)
    env = dict(os.environ, LEAN_PATH=str(d)+os.pathsep+str(lower), PATH=str(sdk)+os.pathsep+os.environ['PATH'])
    sp.run([sdk/'lean','-DwarningAsError=true','-o','DefaultCleanup.olean','DefaultCleanup.lean'],cwd=d,env=env,check=True)
    sp.run([sdk/'leanchecker','DefaultCleanup'],cwd=d,env=env,check=True)
    w = d/'sources/cache/joined'
    w.mkdir(parents=True)
    with tarfile.open(hist.parent/'joined-c5b5a9143/sources.tar.gz') as tar:
        for member in tar:
            if member.isfile() and member.name.startswith('cache/joined/') and member.name.endswith('.lean'):
                tar.extract(member,d/'sources',filter='data')
    sp.run(['patch','-s','-p1','-i',hist.parent/'joined-ceeccc32/cache/source.patch'],cwd=w,check=True)
    script = (here/'cache.py').read_text().replace("S=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin'",'S=Path('+repr(str(sdk))+')')
    (d/'cache.py').write_text(script)
    sp.run([sys.executable,d/'cache.py'],check=True)
    assert json.load(gzip.open(d/'cache-bindings.json.gz')) == json.load(gzip.open(here/'cache-bindings.json.gz'))
    controls = (hist/'cache-controls.py').read_text().replace('LEAN_PATH=str(w)','LEAN_PATH=str(w)+os.pathsep+str(j.parent/"lower")')
    (d/'controls.py').write_text(controls)
    sp.run([sys.executable,d/'controls.py',repo,d/'sources',sdk],check=True)
    packed = gzip.compress(json.dumps(records,sort_keys=True).encode(),mtime=0)
    (d/'normal.gz').write_bytes(packed)
    script = (features/'rebind.py').read_text().replace(before,after).replace('ec25bee36829f8dec48ff0264bf823a5da2ec5040e62e25869e2d22d10dcac17',sha(packed))
    if args.guarded_lower:
        hook = "    def collect(file, previous, variant):"
        assert script.count(hook) == 1
        script = script.replace(hook, hook + """
        import shutil
        saved = KEEP
        root = file.parent / ('upper' if variant == 'ordinary' else 'fixed')
        shutil.copytree(root, saved/'add-upper'/('base' if variant == 'ordinary' else 'fixed'))
        shutil.copyfile(file, saved/('observed.gz' if variant == 'ordinary' else 'chain.gz'))""".replace("KEEP", "Path("+repr(str(d))+")"))
    (d/'rebind.py').write_text(script)
    sp.run([sys.executable,d/'rebind.py','add',lower,d/'normal.gz',sdk,d/'add.gz'],cwd=repo,check=True)
    assert json.load(gzip.open(d/'add.gz')) == json.load(gzip.open(here/'add.gz'))
    if args.guarded_lower:
        guarded = args.guarded_lower.resolve()
        (d/'guarded').symlink_to(guarded, target_is_directory=True)
        (d/'successor').mkdir()
        for n in records:
            rel = Path(*n.split('.')).with_suffix('.lean')
            if n.startswith('Patchelf'):
                assert (guarded/rel).read_bytes() == sp.check_output(['git','-C',repo,'show','779d9fe0b50651aa3a71ef93a8f6fcb2aed2895d:lean/'+str(rel)])
        executable = (here/'guarded.py').read_text().replace("sdk=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin'", "sdk=Path("+repr(str(sdk))+")")
        (d/'guarded.py').write_text(executable)
        sp.run([sys.executable,d/'guarded.py'],check=True)
        for result in (here/'guarded').glob('*-bindings.gz'):
            assert json.load(gzip.open(d/'successor'/result.name)) == json.load(gzip.open(result))
