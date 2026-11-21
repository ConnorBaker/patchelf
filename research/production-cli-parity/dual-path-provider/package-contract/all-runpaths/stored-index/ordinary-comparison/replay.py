"""Compare real normal forced SET with Stored --apply, without a CLI build.

python3 replay.py SDK_BIN SELECTED_027b UPSTREAM_2b4b [--record]
All generated files live in a self-removing TemporaryDirectory.
"""
import gzip
import hashlib
import json
from pathlib import Path
import struct
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SDK, SELECTED, UPSTREAM = map(lambda s: Path(s).resolve(), sys.argv[1:4])


def sha(b):
    return hashlib.sha256(b).hexdigest()


def sections(b):
    off, = struct.unpack_from('<Q', b, 40)
    size, count, names = struct.unpack_from('<HHH', b, 58)
    ss = [struct.unpack_from('<IIQQQQIIQQ', b, off+i*size) for i in range(count)]
    return off, size, ss, ss[names][4]


def table(b):
    _, _, ss, _ = sections(b)
    dyn, = [s for s in ss if s[1] == 6]
    return dyn, ss[dyn[6]], rows(b, dyn[4], dyn[5])


def rows(b, at, size):
    out = []
    for pos in range(at, at+size, 16):
        tag, val = struct.unpack_from('<QQ', b, pos)
        if tag == 0:
            return out
        out.append((pos, tag, val))
    raise AssertionError('missing terminator')


def observation(b):
    dyn, pool, linked = table(b)
    ph, = struct.unpack_from('<Q', b, 32)
    size, count = struct.unpack_from('<HH', b, 54)
    ps = [struct.unpack_from('<IIQQQQQQ', b, ph+i*size) for i in range(count)]
    dp, = [p for p in ps if p[0] == 2]
    mapped = rows(b, dp[2], dp[5])
    va, = [v for _, t, v in mapped if t == 5]
    p, = [p for p in ps if p[0] == 1 and p[3] <= va < p[3]+p[5]]
    origin = p[2]+va-p[3]
    def names(rs, base):
        return [[t, b[base+v:b.index(0, base+v)].decode()]
                for _, t, v in rs if t in [1, 14, 15, 29]]
    _, _, ss, ns = sections(b)
    named, = [s for s in ss if b[ns+s[0]:b.index(0, ns+s[0])] == b'.dynstr']
    return dict(linked=names(linked, pool[4]), mapped=names(mapped, origin),
                oldPoolQuery=list(b[pool[4]+72:pool[4]+75]),
                namedPoolQuery=list(b[named[4]+72:named[4]+75]),
                earlierTagQuery=list(b[dyn[4]+16:dyn[4]+17]),
                oldSpellingOccurrences=b.count(b'qZ\0'))


def main(root):
    assert sha(SELECTED.read_bytes()) == '24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768'
    assert sha(UPSTREAM.read_bytes()) == '48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
    raw = gzip.decompress((HERE.parent/'retained-index/seed.elf.gz').read_bytes())
    assert sha(raw) == '08d1beea84ebf63a49273db36e6ea58ce61439ecf715fc7e9b29b698f13b86cf'
    dyn, pool, rs = table(raw)
    slot = next(i for i, (_, t, _) in enumerate(rs) if t == 15)
    assert (pool[4], rs[slot][0]+8, rs[slot][2]) == (912, 64944, 72)
    base = bytearray(raw)
    for code in [73, 328]:
        base[pool[4]+code:pool[4]+code+2] = b'Z\0'
    def fixture(paths):
        b = bytearray(base)
        allrows = [(t, v) for _, t, v in rs]
        allrows[slot:slot+1] = paths
        assert len(allrows)+1 <= dyn[5]//16
        for i, row in enumerate(allrows+[(0, 0)]):
            struct.pack_into('<QQ', b, dyn[4]+16*i, *row)
        return bytes(b)
    inputs = [(k, fixture(paths), wanted) for k, paths, wanted in [
        ('r-same', [(15, 72)], 'qZ'), ('u-same', [(29, 72)], 'qZ'),
        ('empty-same', [(29, 0)], ''), ('u-suffix', [(29, 72)], 'Z'),
        ('duplicate-u-same', [(29, 72), (29, 72)], 'qZ'),
        ('r-u-r-same', [(15, 73), (29, 72), (15, 72)], 'qZ'),
        ('u-r-different', [(29, 72), (15, 73)], 'qZ')]]
    seed = root/'named-source'
    seed.write_bytes(fixture([(29, 72)]))
    named = bytearray(base[pool[4]:pool[4]+pool[5]])
    named[73] = ord('W')
    (root/'pool').write_bytes(named)
    target = root/'named-split'
    build = sp.run(['objcopy', '--rename-section', '.dynstr=.runtime', '--add-section',
                    '.dynstr='+str(root/'pool'), seed, target], capture_output=True, check=True)
    split = bytearray(target.read_bytes())
    off, size, ss, names = sections(split)
    for i, s in enumerate(ss):
        if split[names+s[0]:split.index(0, names+s[0])] == b'.dynstr':
            struct.pack_into('<I', split, off+i*size+4, 3)
            struct.pack_into('<Q', split, off+i*size+8, 0)
    inputs.append(('different-named-pool', bytes(split), 'qZ'))
    results = []
    for key, source, wanted in inputs:
        src = root/(key+'.src')
        src.write_bytes(source)
        record = dict(case=key, request=wanted, sourceSHA=sha(source), before=observation(source), editors={})
        for label, editor in [('upstream', UPSTREAM), ('production', SELECTED), ('stored', None)]:
            out = root/(key+'.'+label)
            out.write_bytes(b'sentinel')
            out.chmod(0o640)
            argv = [editor, '--force-rpath', '--set-rpath', wanted, '--output', out, src] if editor else [
                sys.executable, HERE.parent/'replay.py', SDK, '--apply', src, wanted, out]
            p = sp.run(list(map(str, argv)), capture_output=True, text=True)
            assert p.returncode == 0, (key, label, p.stderr)
            data = out.read_bytes()
            printed = sp.check_output([UPSTREAM, '--print-rpath', out], text=True)
            record['editors'][label] = dict(exit=p.returncode, stdout=p.stdout,
                stderr=p.stderr.replace(str(root), '<stage>'), outputSHA=sha(data),
                size=len(data), mode=oct(out.stat().st_mode & 0o777), after=observation(data),
                changed=[i for i, (a, b) in enumerate(zip(source, data)) if a != b], printed=printed)
            assert src.read_bytes() == source
        ed = record['editors']
        equal = key in ['r-same', 'u-same', 'empty-same', 'r-u-r-same']
        assert (ed['upstream']['outputSHA'] == ed['stored']['outputSHA']) == equal
        assert (ed['production']['outputSHA'] == ed['stored']['outputSHA']) == (equal or key == 'different-named-pool')
        results.append(record)
        print(key, 'PASS', flush=True)
    report = dict(selectedSource='027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6',
        selectedSHA=sha(SELECTED.read_bytes()), upstreamSource='2b4b49d36b62690860414dd127f567be4f1f3208',
        upstreamSHA=sha(UPSTREAM.read_bytes()), seedSHA=sha(raw), runs=results,
        scope='Finite ordinary CLI and stored-constructor comparison; no loader-equivalence theorem')
    if '--record' in sys.argv:
        (HERE/'results.json').write_text(json.dumps(report, indent=2)+'\n')
    else:
        assert report == json.loads((HERE/'results.json').read_bytes())


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='forced-stored-replay-') as tmp:
        main(Path(tmp))
