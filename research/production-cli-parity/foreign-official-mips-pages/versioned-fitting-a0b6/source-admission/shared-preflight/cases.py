"""Reconstruct every source from Git and check the original-only qualifier and fresh public result."""
import argparse, gzip, hashlib, json, os, subprocess, tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
args = argparse.ArgumentParser(description=__doc__)
args.add_argument('--lean', required=True, type=Path)
args.add_argument('--lib', required=True, type=Path)
args.add_argument('--native', type=Path, help='optional frozen c6c9dc6c patchelf')
cfg = args.parse_args()
sha = lambda b: hashlib.sha256(b).hexdigest()
env = dict(os.environ, LEAN_PATH=str(cfg.lib.resolve()))
def member(rev, name):
    path = 'research/production-cli-parity/foreign-official-mips-pages/' + name
    return gzip.decompress(subprocess.check_output(['git', 'show', rev + ':' + path], cwd=here))
with tempfile.TemporaryDirectory() as work:
    d = Path(work)
    original = member('471decca', 'version-filename-origin/source.gz')
    big = member('0be8af707', 'existing-path-6e/mipsbe-original.elf.gz')
    for k, info in json.loads((here / 'fixtures.json').read_text()).items():
        b = bytearray(big if k == 'big-endian' else original)
        for pos, text in info['writes']:
            value = bytes.fromhex(text)
            b[pos:pos + len(value)] = value
        assert sha(b) == info['sha256'], k
        (d / k).write_bytes(b)
    def check(module, files, result):
        output = subprocess.check_output([cfg.lean.resolve(), '-DwarningAsError=true', '--run',
            here / (module + '.lean'), *files], env=env)
        assert output == (here / result).read_bytes(), module
    layouts = 'source inactive need-inside pool-addr sym-addr both-link source-full inactive-full need-inside-full big-endian split-versions'.split()
    check('PublicCase', [d / s for s in layouts], 'unsplit-cases.log')
    check('CountedCases', [d / 'source', d], 'unsplit-counted.log')
    check('Ablation', [d / s for s in 'source provider-both provider-linked provider-loaded aux-both'.split()], 'ablation.log')
    check('EqualOverlap', [d / s for s in 'provider-both provider-linked provider-loaded aux-both'.split()], 'equal-overlap.log')
    if cfg.native:
        native = cfg.native.resolve()
        assert sha(native.read_bytes()) == '7ef52a1713172ca365539b3843a16e7b5135441369f52bb14791913b28ee8d3c'
        expected = json.loads((here / 'counted-native.json').read_text())
        for key, entry in expected.items():
            output = d / (key + '.native')
            subprocess.run([native, '--force-rpath', '--set-rpath', '@' + str(d / (key + '.req')),
                '--output', output, d / 'source'], check=True)
            assert sha(output.read_bytes()) == entry['native']
            if entry['sourcePlanMatches']:
                assert output.read_bytes() == (d / (key + '.out')).read_bytes()
    print('11 layouts, 6 counted requests and five original-retention controls matched')
