"""Independent ninth boundary: role-final agreement does not imply role-active agreement.
Uses the same SDK/selected/upstream arguments as replay.py; self-removing scratch.
"""
import gzip
import json
from pathlib import Path
import runpy
import struct
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
lib = runpy.run_path(str(HERE/'replay.py'))
sha, table, sections, observation = (lib[n] for n in ['sha', 'table', 'sections', 'observation'])
SDK, SELECTED, UPSTREAM = (lib[n] for n in ['SDK', 'SELECTED', 'UPSTREAM'])
assert sha(SELECTED.read_bytes()) == '24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768'
assert sha(UPSTREAM.read_bytes()) == '48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'

with tempfile.TemporaryDirectory(prefix='forced-stored-active-') as tmp:
    root = Path(tmp)
    b = bytearray(gzip.decompress((HERE.parent/'retained-index/seed.elf.gz').read_bytes()))
    assert sha(b) == '08d1beea84ebf63a49273db36e6ea58ce61439ecf715fc7e9b29b698f13b86cf'
    dyn, pool, rs = table(b)
    for code in [73, 328]:
        b[pool[4]+code:pool[4]+code+2] = b'Z\0'
    old = [(t, v) for _, t, v in rs]
    i = next(i for i, (t, _) in enumerate(old) if t == 15)
    old[i:i+1] = [(29, 73), (15, 328)]
    for i, row in enumerate(old+[(0, 0)]):
        struct.pack_into('<QQ', b, dyn[4]+16*i, *row)
    original = root/'original'
    original.write_bytes(b)
    linked = bytearray(b[pool[4]:pool[4]+pool[5]])
    linked[73] = ord('W')
    (root/'pool').write_bytes(linked)
    src = root/'source'
    sp.run(['objcopy', '--add-section', '.newstrings='+str(root/'pool'), original, src],
           capture_output=True, check=True)
    b = bytearray(src.read_bytes())
    off, width, ss, names = sections(b)
    new, = [i for i, s in enumerate(ss) if b[names+s[0]:b.index(0, names+s[0])] == b'.newstrings']
    di, = [i for i, s in enumerate(ss) if s[1] == 6]
    struct.pack_into('<I', b, off+new*width+4, 3)
    struct.pack_into('<Q', b, off+new*width+8, 0)
    struct.pack_into('<I', b, off+di*width+40, new)
    src.write_bytes(b)
    report = dict(request='Z', sourceSHA=sha(b), before=observation(b), editors={})
    for label, editor in [('upstream', UPSTREAM), ('production', SELECTED), ('stored', None)]:
        out = root/label
        out.write_bytes(b'sentinel')
        argv = [editor, '--force-rpath', '--set-rpath', 'Z', '--output', out, src] if editor else [
            sys.executable, HERE.parent/'replay.py', SDK, '--apply', src, 'Z', out]
        p = sp.run(list(map(str, argv)), capture_output=True, text=True)
        data = out.read_bytes()
        result = dict(exit=p.returncode, stdout=p.stdout, stderr=p.stderr.replace(str(root), '<stage>'),
                      outputSHA=sha(data), destinationUnchanged=data == b'sentinel')
        if p.returncode == 0:
            result['after'] = observation(data)
        report['editors'][label] = result
    ed = report['editors']
    assert ed['upstream']['exit'] == ed['stored']['exit'] == 0
    assert ed['upstream']['outputSHA'] == ed['stored']['outputSHA']
    assert ed['production']['exit'] == 1 and ed['production']['destinationUnchanged']
    assert 'linked string-pool ownership differs' in ed['production']['stderr']
    assert src.read_bytes() == b
    if '--record' in sys.argv:
        (HERE/'active.json').write_text(json.dumps(report, indent=2)+'\n')
    else:
        assert report == json.loads((HERE/'active.json').read_bytes())
    print('independent role-active boundary PASS')
