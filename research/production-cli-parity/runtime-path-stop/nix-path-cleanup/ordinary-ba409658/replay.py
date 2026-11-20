"""Replay public path edits, Nix reference membership and native call results."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

parser = argparse.ArgumentParser(description=__doc__)
for name in ('editor', 'scanner', 'packet', 'sources', 'path-reader', 'store-path', 'out'):
    parser.add_argument('--' + name, type=Path, required=True)
args = parser.parse_args()
out = args.out.resolve()
out.mkdir()
reference = args.store_path.name
key = reference.split('-', 1)[0].encode()
old = str(args.store_path) + '/path'
short = '$ORIGIN/new'
growing = '/new/' + 151 * 'b'
packet = args.packet.resolve()

def run(*argv):
    return subprocess.check_output(argv, cwd=out).decode().strip()

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def read_pool(data):
    pos = struct.unpack_from('<Q', data, 40)[0]
    stride, count = struct.unpack_from('<HH', data, 58)
    rows = [struct.unpack_from('<II4QII2Q', data, pos + stride*i) for i in range(count)]
    sym, = [row for row in rows if row[1] == 11]
    return rows[sym[6]][4:6]

def observe(file, symbol=None):
    data = file.read_bytes()
    start, size = read_pool(data)
    hits = run(args.scanner, file, reference).splitlines()
    assert hits in ([], [reference])
    result = dict(sha256=sha(file), nix=hits, total_hashes=data.count(key),
                  pool_offset=start, pool_hashes=data[start:start+size].count(key),
                  runtime_path=run(args.path_reader, file))
    if symbol is None:
        result['32_executed_bytes'] = run(sys.executable, packet/'code-read/reader.py', file)
    else:
        r = run(sys.executable, packet.parent/'compound-rename/callable/lookup.py', file, symbol)
        result['called'] = json.loads(r)[symbol]
    return result

def edit(src, tag, path, mode, symbol=None):
    dest = out/(tag+'.so')
    before = sha(src)
    opts = ['--force-rpath'] if mode == 'force' else []
    run(args.editor, *opts, '--set-rpath', path, '--output', dest, src)
    assert sha(src) == before
    result = observe(dest, symbol)
    result['printed'] = run(args.editor, '--print-rpath', dest)
    return result

sources, outputs = {}, {}
for name, export in [('disjoint','stub'), ('suffix','path'), ('last31',old[old.index(key.decode())+1:]),
                     ('all32',old[old.index(key.decode()):]), ('whole',old), ('independent','stub')]:
    src = args.sources/(name+'.so')
    sources[name] = observe(src, export)
    for length, request in [('short', short), ('growing', growing)]:
        for mode in ['run', 'force']:
            tag = '-'.join([name,length,mode])
            outputs[tag] = edit(src, tag, request, mode, export)

code = {}
for kind in ['pool','independent']:
    assembly = (packet/'code-read/read-hash.s').read_text()
    if kind == 'independent':
        assembly += '\n.section .rodata,"a"\nreference:\n.ascii "'+key.decode()+'"\n'
    (out/'source.s').write_text(assembly)
    run('as', '-o', 'source.o', 'source.s')
    src = out/('code-'+kind+'.so')
    def link(*extra):
        run('ld', '-s','-shared','--hash-style=gnu','-soname',short,'-rpath',old,*extra,'source.o','-o',src)
    if kind == 'pool':
        link('--defsym=reference=ADDR(.dynstr)')
        data = src.read_bytes()
        start, size = read_pool(data)
        offset = data.index(key, start, start+size)-start
        link('--defsym=reference=ADDR(.dynstr)+'+str(offset))
    else:
        link()
    code[kind] = {'source':observe(src)}
    for length, request in [('short',short), ('growing',growing)]:
        for mode in ['run','force']:
            code[kind][length+'-'+mode] = edit(src, 'code-'+kind+'-'+length+'-'+mode, request, mode)
report = {'reference':reference, 'editor':sha(args.editor), 'scanner':sha(args.scanner),
          'queries':{'short':short, 'growing':growing}, 'sources':sources, 'outputs':outputs,'code':code}

# Construct two source-directed short edits and test the same byte restoration
# in both emitted placements. The short writer's NUL shares the watched span.
original = (out/'code-pool.so').read_bytes()
pht, = struct.unpack_from('<Q', original, 32)
stride, count = struct.unpack_from('<HH', original, 54)
headers = [struct.unpack_from('<II6Q', original, pht+i*stride) for i in range(count)]
dynamic, = [h for h in headers if h[0] == 2]
rows = {}
for i in range(dynamic[2], dynamic[2]+dynamic[5], 16):
    tag, val = struct.unpack_from('<QQ', original, i)
    if tag == 0:
        break
    rows[tag] = (i, val)
assert original.count(key) == 1
site = original.index(key)
alternatives = {}
for mode, tag in [('run',29), ('force',15)]:
    raw = bytearray(original)
    struct.pack_into('<QQ', raw, rows[29][0], tag, rows[14][1])
    file = out/('original-index-'+mode+'.so')
    file.write_bytes(raw)
    seen = observe(file)
    assert seen['runtime_path'] == str(tag)+' '+short and seen['32_executed_bytes'] == key.hex()
    assert seen['nix'] == [reference]
    alternatives['original-index-'+mode] = {'observed':seen, 'changed_offsets':[
        i for i,(x,y) in enumerate(zip(original,raw)) if x!=y]}
    for length,request in report['queries'].items():
        file = out/('code-pool-'+length+'-'+mode+'.so')
        raw = bytearray(file.read_bytes())
        raw[site:site+len(key)] = key
        witness = out/('restored-'+length+'-'+mode+'.so')
        witness.write_bytes(raw)
        seen = observe(witness)
        assert seen['32_executed_bytes'] == key.hex() and seen['nix'] == [reference]
        correct = seen['runtime_path'] == str(tag)+' '+request
        assert correct == (length == 'growing')
        alternatives['restored-'+length+'-'+mode] = {'observed':seen,'source_offset':site,'requested_path':correct}
report['alternatives'] = alternatives
(out/'results.json').write_text(json.dumps(report,indent=2)+'\n')
