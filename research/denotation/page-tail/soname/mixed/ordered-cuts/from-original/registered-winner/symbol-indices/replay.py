"""Compare the complete source-certified command with its stricter selected-symbol interpretation."""
import argparse
import gzip
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import tarfile
import struct

HERE = Path(__file__).resolve().parent
WINNER = HERE.parent
PREPARED = WINNER.parent / 'prepared'
sys.path.insert(0, str(PREPARED))
from bind import collect, sha

NEW = ('DecodeCore', 'Refinement', 'SymbolIndices', 'SymbolShape', 'SymbolRoles')
ORDER = NEW + ('ActualRoles', 'CleanCase', 'CutWire', 'CutReadback', 'Prepared', 'PreparedCase', 'ReachedCommit', 'PublicMain')

def ledger(path):
    return json.loads(gzip.decompress(path.read_bytes()))

def split_counts(sdk, proof, product, output):
    with tarfile.open(WINNER.parents[2] / 'fixtures.tar.gz') as archive:
        source = bytearray(archive.extractfile('base').read())
    source[0xf0+24+4] = 17
    struct.pack_into('<HQQ', source, 0xf0+24+6, 8, 0x400210, 8)
    count = bytearray(source)
    struct.pack_into('<Q', count, 720+3*64+32, 48)
    struct.pack_into('<QQQ', count, 720+6*64+16, 0x400120, 288, 24)
    link = bytearray(source)
    struct.pack_into('<I', link, 720+3*64+40, 10)
    controls = [
        (count, '1633a9b2cd00e38ec81626c0b8a65309ba9f6dbae172b0cdfdeefe14ab5fb95e',
         '4e9cab29366c50c978faa6ca10fb85cfd960695f23af45f9562f668d5a57e9d0', 'projected symbol ordinal outside original name table'),
        (link, '517dae85d9e67f4c50cd0ad881a58b7aa2b24a23a52b8c8cd10d515f95f1816d',
         'b4eaea308bca0dbced68aeb7ec68a5c6a09a72cb7fd02088cc2b733448fc6ea7', 'elected name bytes through NUL')]
    original = output / 'symbol-source.elf'
    for image, digest, answer, why in controls:
        original.write_bytes(image)
        assert sha(original) == digest
        for driver, roots, expected in [(proof, [proof, product], 0), (output, [output, proof, product], 1)]:
            dest = output / ('symbol-result-' + str(expected))
            dest.unlink(missing_ok=True)
            env = os.environ | {'PATH': str(sdk) + ':' + os.environ['PATH'], 'LEAN_PATH': ':'.join(map(str, roots))}
            proc = subprocess.run([sdk / 'lean', '--run', 'PreparedCase.lean', original, '$ORIGIN/../lib/long-directory-name', dest],
                                  cwd=driver, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            assert proc.returncode == expected, proc.stdout
            if expected:
                assert not dest.exists() and why in proc.stdout
            else:
                assert sha(dest) == answer

def compare(sdk, symbols, proof, product, output):
    parent = ledger(WINNER / 'bindings.json.gz')
    candidate = ledger(HERE / 'bindings.json.gz')
    normal = WINNER.parents[1] / 'normal-native-92d3438f4/main.json.gz'
    assert collect(list(parent['roots']), [proof, product], sdk, normal) == parent
    assert set(candidate['modules']) - set(parent['modules']) == set(NEW)
    copies = set(NEW) | {'ActualRoles'}
    for name, entry in parent['modules'].items():
        if name not in candidate['modules']:
            continue
        if candidate['modules'][name]['source'] != entry['source']:
            assert name == 'ActualRoles'
    while True:
        reached = {n for n, v in candidate['modules'].items() if copies.intersection(v['direct'])}
        if reached <= copies:
            break
        copies.update(reached)
    assert copies == set(ORDER)
    env = os.environ | {'PATH': str(sdk) + ':' + os.environ['PATH'], 'LEAN_PATH': f'{output}:{proof}:{product}'}
    def run(cmd):
        subprocess.run(cmd, env=env, cwd=output, check=True)
    for name in ORDER:
        src = name + '.lean'
        shutil.copyfile((symbols if name in NEW else proof) / src, output / src)
        if name == 'ActualRoles':
            run(['patch', '--quiet', '-p0', '-i', PREPARED / 'role-names/symbols/reopen.patch'])
        assert sha(output / src) == candidate['modules'][name]['source'], name
        run([sdk / 'lean', '-DwarningAsError=true', '-o', name + '.olean', src])
    assert collect(list(candidate['roots']), [output, proof, product], sdk, normal) == candidate
    for name in ('PublicMain', 'ReachedCommit', 'Prepared'):
        run([sdk / 'leanchecker', name])
    for roots in [('PublicMain',), ('ReachedCommit', 'PreparedCase')]:
        audit = (proof / 'AuditTemplate').read_text().replace('import WinnerCase', '\n'.join('import ' + root for root in roots))
        (output / 'AuditSymbols.lean').write_text(audit)
        run([sdk / 'lean', '-DwarningAsError=true', 'AuditSymbols.lean'])
    runpy.run_path(str(WINNER / 'controls.py'))['run_cases'](sdk, output, env, output)
    split_counts(sdk, proof, product, output)

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('sdk', type=Path)
    ap.add_argument('donor', type=Path, help='authenticated flat normal product')
    ap.add_argument('--symbols', type=Path, default=PREPARED / 'role-names/symbols')
    ap.add_argument('--baseline', type=Path, help='canonical parent stage with proof and product directories')
    a = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='ordered-symbols-') as t:
        work = Path(t)
        upper = work / 'extra'
        upper.mkdir()
        base = a.baseline.resolve() if a.baseline else work / 'base'
        if not a.baseline:
            base.mkdir()
            runpy.run_path(str(PREPARED / 'replay.py'))['build'](a.sdk.resolve(), a.donor.resolve(), WINNER, base)
        compare(a.sdk.resolve(), a.symbols.resolve(), base / 'proof', base / 'product', upper)
