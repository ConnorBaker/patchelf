"""Rebuild the ordered ordinary mover from pinned source and check full output files."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
selected = here.parent
old = runpy.run_path(str(selected / 'checked-move/replay.py'))
repo = old['repo']
placement = selected / 'moved-versions/after-clean/placement'
native = json.loads(gzip.decompress((placement / 'native-70ce8a2c5/main.json.gz').read_bytes()))
product_rev = native['source']
prior = json.loads(gzip.decompress((selected / 'checked-move/bindings.json.gz').read_bytes()))

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def sources(upper, lower, earlier):
    """Instantiate the actual shared 74 source recipe before generalizing its 70 selector."""
    for name in ['Patchelf/Elf/MappedPathSet.lean', 'Patchelf/CLI/Flags.lean']:
        path = earlier / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(old['git'](repo, old['pin'], 'lean/' + name))
    old['materialize'](upper, earlier, prior)
    for name, rec in prior.items():
        if not name.startswith(('Cli.', 'Patchelf.')):
            assert sha(upper / (name + '.lean')) == rec['sourceSHA'], name
    old['base']['old'].generate((lower / 'Patchelf/Elf/MappedPathSet.lean').read_text(),
                                upper / 'Schedule.lean')
    subprocess.run(['patch', '--quiet', '-p1', '-i', here / 'policy.patch'], check=True, cwd=upper)
    for name in ['BothPolicies', 'BothCases', 'ImportObservation', 'Audit']:
        shutil.copyfile(here / (name + '.lean'), upper / (name + '.lean'))

def cases(fixture):
    installed = fixture.read_bytes()
    slack = bytearray(installed)
    struct.pack_into('<QQ', slack, 0xff480, 0x6ffffff0, 0xf0068)
    tight, blocked = bytearray(slack), bytearray(slack)
    tight[999555] = 0xa5
    blocked[999554] = 0xa5
    plain = gzip.decompress((placement.parent / 'one-import/plain.so.gz').read_bytes())
    small = bytearray(plain)
    assert small[3952] == 24
    small[3952] = 228
    return {'installed': installed, 'slack-original': slack, 'tight-original': tight,
            'blocked': blocked, 'plain': plain, 'moved4096.so': small}

def check_cases(original, selected_cases, expected, root, up, sdk, run):
    inputs = cases(original)
    for name in selected_cases or inputs:
        rec = expected['cases'][name]
        path, out = root / name, root / (name + '.out')
        path.write_bytes(inputs[name])
        assert sha(path) == rec['inputSHA'], name
        text = run(sdk / 'lean', '-DwarningAsError=true', '--run', 'BothCases.lean', path, out).strip()
        assert text == rec['message'], (name, text)
        assert (sha(out) if out.exists() else None) == rec['outputSHA'], name
        if name == 'plain':
            cell = here / 'ImportCellCase.lean'
            assert sha(cell) == expected['cellCounterexample']['sourceSHA']
            shutil.copyfile(cell, up / cell.name)
            result = run(sdk / 'lean', '-DwarningAsError=true', '--run', cell.name, path)
            assert result.strip().splitlines() == expected['cellCounterexample']['report']
            priority = here / 'PriorityCase.lean'
            assert sha(priority) == expected['earlierPriority']['sourceSHA']
            shutil.copyfile(priority, up / priority.name)
            dest = root / 'priority'
            observed = run(sdk / 'lean', '-DwarningAsError=true', '--run', priority.name, path, dest)
            assert observed.strip().splitlines() == expected['earlierPriority']['report']
            for arm in ['preferred', 'typed']:
                assert sha(dest.with_suffix('.' + arm)) == rec['nativePublishedSHA']
        print(name, text, flush=True)

def verify(args):
    sdk = args.sdk.resolve()
    manifest = json.loads(gzip.decompress((here / 'bindings.json.gz').read_bytes()))
    expected = json.loads((here / 'results.json').read_text())
    assert sha(here / 'bindings.json.gz') == expected['importManifestSHA']
    assert sha(placement / 'native-70ce8a2c5/main.json.gz') == expected['normalLedgerSHA']
    assert product_rev == expected['source']
    with tempfile.TemporaryDirectory(prefix='adaptive-ordinary-') as temp:
        root = Path(temp)
        lo, up = root / 'product', root / 'research'
        lo.mkdir()
        up.mkdir()
        env = os.environ | {'PATH': f'{sdk}:{os.environ["PATH"]}', 'LEAN_PATH': f'{up}:{lo}'}
        def run(*cmd, cwd=up):
            return subprocess.check_output(cmd, cwd=cwd, env=env, text=True)
        assert 'version 4.29.1' in run(sdk / 'lean', '--version')
        (root / 'version').write_bytes(old['git'](repo, product_rev, 'version'))
        built = set()
        for n, record in manifest.items():
            if not n.startswith(('Patchelf.', 'Cli.')):
                continue
            rel = Path(*n.split('.')).with_suffix('.lean')
            path = lo / rel
            path.parent.mkdir(exist_ok=True, parents=True)
            if n.startswith('Cli.'):
                if args.product:
                    src = (args.product / rel).read_bytes()
                else:
                    src = old['git'](args.cli or repo / 'lean/.lake/packages/Cli', old['cli'], rel)
            else:
                src = old['git'](repo, product_rev, Path('lean') / rel)
            path.write_bytes(src)
            assert sha(path) == record['sourceSHA'], n
            if args.product and n in native['modules']:
                for ext, digest in native['modules'][n]['facets'].items():
                    facet = args.product / rel.with_suffix(ext)
                    assert sha(facet) == digest, (n, ext)
                    (lo / rel.with_suffix(ext)).symlink_to(facet.resolve())
                built.add(n)
        sources(up, lo, root / 'earlier')
        checked = set()
        def build(n):
            if n in checked:
                return
            rec = manifest[n]
            for dep in rec['direct']:
                build(dep)
            owner = lo if n.startswith(('Patchelf.', 'Cli.')) else up
            rel = Path(*n.split('.')).with_suffix('.lean')
            assert sha(owner / rel) == rec['sourceSHA'], n
            actual = []
            for line in run(sdk / 'lean', '--deps', rel, cwd=owner).splitlines():
                p = Path(line)
                if p.is_relative_to(sdk.parent):
                    continue
                dep = p.relative_to(lo if p.is_relative_to(lo) else up)
                actual.append('.'.join(dep.with_suffix('').parts))
                assert p.is_file(), p
            assert sorted(actual) == sorted(rec['direct']), (n, actual)
            if n not in built:
                run(sdk / 'lean', '-DwarningAsError=true', '-o', rel.with_suffix('.olean'), rel, cwd=owner)
            checked.add(n)
        build('BothCases')
        assert len(checked) == len(manifest)
        run(sdk / 'leanchecker', '--fresh', 'BothPolicies')
        assert run(sdk / 'lean', '-DwarningAsError=true', 'Audit.lean').strip() == expected['audit']
        if args.with_prefix:
            subprocess.run([sys.executable, args.with_prefix.resolve(), up, lo], cwd=up, env=env, check=True)
        if args.proofs_only:
            return
        check_cases(args.original,args.case,expected,root,up,sdk,run)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sdk', type=Path)
    parser.add_argument('original', type=Path)
    parser.add_argument('--product', type=Path, help='flat authenticated 70ce native prefix')
    parser.add_argument('--cli', type=Path, help='pinned Cli Git checkout for a cold build')
    parser.add_argument('--case', action='append')
    parser.add_argument('--proofs-only', action='store_true')
    parser.add_argument('--with-prefix', type=Path)
    verify(parser.parse_args())
