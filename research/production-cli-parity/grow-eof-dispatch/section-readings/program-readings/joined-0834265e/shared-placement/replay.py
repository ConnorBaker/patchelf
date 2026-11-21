"""Reconstruct the small kernel comparison from Git, or check the complete public closure."""
import argparse
import functools
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = '0834265e405e6e8a8ccaab78c8fdb642c58a1a6c'
PRODUCT = 'ad5f4ea96c8679ba6a978bda009c366d1b708d87'
GROW = 'Patchelf.Elf.GrowEOF'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--repo', required=True, type=Path)
parser.add_argument('--sdk-bin', required=True, type=Path)
parser.add_argument('--baseline', type=Path, help='Optional full parent 210-module proof tier')
parser.add_argument('--verified', type=Path, help='Audit and exercise a complete already-built joined tier')
args = parser.parse_args()
sdk = args.sdk_bin.resolve()
repo = args.repo.resolve()

def git(spec):
    return subprocess.check_output(['git', '-C', repo, 'show', spec])

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def ledger(path):
    return json.loads(gzip.decompress(path.read_bytes()))

original = ledger(HERE.parent / 'bindings.json.gz')
expected = ledger(HERE / 'bindings.json.gz') if args.baseline or args.verified else None

@functools.cache
def closure(mod):
    return {mod}.union(*(closure(d) for d in original[mod]['direct']))

def path(mod):
    return Path(*mod.split('.'))

with tempfile.TemporaryDirectory(prefix='patchelf-shared-placement-') as temp:
    stage = Path(temp)
    lib = stage / 'lean'
    lib.mkdir()
    env = dict(os.environ, PATH=str(sdk)+':'+os.environ['PATH'], LEAN_PATH=str(lib))
    def run(cmd, cwd=lib, **kwargs):
        return subprocess.run(cmd, cwd=cwd, env=env, check=True, **kwargs)

    (stage/'version').write_bytes(git(PARENT+':version'))
    complete = bool(args.baseline or args.verified)
    wanted = set(original) if complete else closure(GROW) | closure('Patchelf.Elf.Parser')
    done = set()
    def bind(mod):
        if mod in done:
            return
        base = original[mod]
        result = expected[mod] if complete else None
        for dep in base['direct']:
            bind(dep)
        stem = path(mod)
        src = stem.with_suffix('.lean')
        (lib/src).parent.mkdir(parents=True, exist_ok=True)
        facets = {'.olean': base['artifact'], **base['facets']}
        if args.verified:
            verified = args.verified.resolve()
            for ext, digest in {'.lean':result['source'], '.olean':result['artifact'], **result['facets']}.items():
                source=verified/stem.with_suffix(ext)
                assert sha(source)==digest, (mod,ext)
                try:
                    os.link(source.resolve(strict=True), lib/stem.with_suffix(ext))
                except OSError:
                    shutil.copyfile(source,lib/stem.with_suffix(ext))
            deps=run([sdk/'lean','--deps',src],capture_output=True,text=True).stdout
            actual={'.'.join(p.relative_to(lib).with_suffix('').parts):sha(p)
                    for p in map(Path,deps.splitlines()) if p.is_relative_to(lib)}
            assert actual==result['direct'], (mod,actual)
            done.add(mod)
            return
        if complete:
            donor = args.baseline.resolve()
            assert sha(donor/src)==base['source'], (mod, 'original source')
            for ext, digest in facets.items():
                assert sha(donor/stem.with_suffix(ext))==digest, (mod, ext)
        if complete and base['source']==result['source']:
            shutil.copyfile(donor/src, lib/src)
        elif mod=='OrderedMeaning':
            text=(donor/src).read_bytes().replace(b'simp [PathRoleValue.request,', b'simp [PathRoleValue.request,PathRoleValue.setPath,')
            (lib/src).write_bytes(text)
        else:
            (lib/src).write_bytes(git(PRODUCT+':lean/'+src.as_posix()))
        if complete:
            assert sha(lib/src)==result['source'], (mod, 'candidate source')
        if complete and all(original[n]['source']==expected[n]['source'] for n in closure(mod)):
            for ext in facets:
                shutil.copyfile(donor/stem.with_suffix(ext), lib/stem.with_suffix(ext))
        else:
            run([sdk/'lean','-s','131072','-DwarningAsError=true','-o',stem.with_suffix('.olean'), src])
        if complete:
            for ext, digest in {'.olean':result['artifact'], **result['facets']}.items():
                assert sha(lib/stem.with_suffix(ext))==digest, (mod, ext)
            deps = run([sdk/'lean', '--deps', src],capture_output=True,text=True).stdout
            actual = {'.'.join(p.relative_to(lib).with_suffix('').parts):sha(p)
                      for p in map(Path,deps.splitlines()) if p.is_relative_to(lib)}
            assert actual==result['direct'], (mod, actual)
        done.add(mod)
    for mod in sorted(wanted):
        bind(mod)

    original_source = git(PARENT+':lean/Patchelf/Elf/GrowEOF.lean').decode()
    import runpy
    module = runpy.run_path(str(HERE/'equations.py'))['module']
    (lib/'Equality.lean').write_text(module(original_source))
    run([sdk/'lean','-DwarningAsError=true','-o','Equality.olean','Equality.lean'])
    run([sdk/'leanchecker','Equality','Patchelf.Elf.GrowEOF'])
    shutil.copyfile(HERE/'Cases.lean',lib/'Cases.lean')
    (stage/'source.elf').write_bytes(git('2b4b49d3:tests/no-rpath-prebuild/no-rpath-amd64'))
    run([sdk/'lean','-DwarningAsError=true','-o','Cases.olean','Cases.lean'])
    run([sdk/'leanchecker','Cases'])
    actual = run([sdk/'lean','--run','Cases.lean',stage/'source.elf'],capture_output=True).stdout
    assert actual==(HERE/'placements.log').read_bytes()
    if complete:
        run([sdk/'leanchecker','Patchelf','GroupedConstruction','Standalone','Patchelf.Main'])
        encoded=stage/'encoded'
        encoded.mkdir()
        run([sdk/'lean','--run',HERE/'Encoded.lean',stage/'source.elf',encoded])
        for line in (HERE/'encoded.sha256').read_text().splitlines():
            digest,name=line.split()
            assert sha(encoded/name)==digest,name
        run([sys.executable,HERE/'commands.py',stage,lib,sdk])
        assert (stage/'commands.json').read_bytes()==(HERE/'commands.json').read_bytes()
        run([sys.executable,HERE.parent/'ordinary.py',stage,lib,sdk,repo])
        prior=repo/'research/production-cli-parity/dual-path-provider/role-action/optional'
        run([sys.executable,HERE/'role_controls.py',stage/'role-check',lib,sdk,repo,prior])
    print('Verified',len(done),'project bindings and all-input placement equality')
