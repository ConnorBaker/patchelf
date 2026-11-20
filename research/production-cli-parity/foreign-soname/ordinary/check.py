"""Matched real-package SONAME controls; no emulation or loader claim for s390x."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

p = argparse.ArgumentParser()
for key in ('arm', 's390x', 'editor', 'upstream', 'work'):
    p.add_argument('--'+key, required=True, type=Path)
p.add_argument('--ld', default='ld')
a = p.parse_args()
a.work.mkdir()
sha = lambda b: hashlib.sha256(b).hexdigest()
expected = {'arm': '3be252240c726af7af9a54e385e660c6302e0d31610231340fa0da118efa252b',
            's390x': 'fa0716c8ae604688134746e733229bfda395f48acab5c3b831fb13544396f8c2'}

def read(data):
    wide = data[4] == 2
    endian = '>' if data[5] == 2 else '<'
    word = 'Q' if wide else 'I'
    get = lambda fmt, pos: struct.unpack_from(endian+fmt, data, pos)
    phoff, shoff = get(word*2, 32 if wide else 28)
    phsize, phnum, shsize, shnum, _ = get('HHHHH', 54 if wide else 42)
    sections = [get('IIQQQQIIQQ' if wide else 'IIIIIIIIII', shoff+i*shsize) for i in range(shnum)]
    segments = [get('IIQQQQQQ' if wide else 'IIIIIIII', phoff+i*phsize) for i in range(phnum)]
    loads = [(r[2],r[3],r[5]) if wide else (r[1],r[2],r[4]) for r in segments if r[0] == 1]
    def mapping(addr, size):
        origins = [off+addr-va for off,va,n in loads if va <= addr and addr+size <= va+n]
        assert len(origins) == 1
        return origins[0]
    def rows(off, size):
        assert off+size <= len(data) and size % (16 if wide else 8) == 0
        result = []
        for pos in range(off,off+size,16 if wide else 8):
            tag, val = get(word*2,pos)
            if tag == 0:
                return result
            result.append((tag,val,pos))
        raise AssertionError('missing DT_NULL')
    def refs(entries, pool, size):
        assert pool+size <= len(data)
        result = []
        for tag, val, _ in entries:
            if tag in (1,14,15,29):
                assert val < size
                stop = data.find(0,pool+val,pool+size)
                assert stop >= 0
                result.append((tag,data[pool+val:stop].decode('ascii')))
        return result
    dynamic, = [r for r in sections if r[1] == 6]
    linked = rows(dynamic[4],dynamic[5])
    pool = sections[dynamic[6]]
    prog, = [r for r in segments if r[0] == 2]
    off, addr, size = (prog[2],prog[3],prog[5]) if wide else (prog[1],prog[2],prog[4])
    assert off == mapping(addr,size)
    runtime = rows(off,size)
    va, = [v for t,v,_ in runtime if t == 5]
    n, = [v for t,v,_ in runtime if t == 10]
    return [refs(linked,pool[4],pool[5]),refs(runtime,mapping(va,n),n)], linked, endian, word

def needed_client(path):
    out = path.with_suffix('.client')
    subprocess.run([a.ld,'-m','armelf_linux_eabi','--no-as-needed','--allow-shlib-undefined',
                    '-shared','-u','zlibVersion','-o',out,path.resolve()],check=True,capture_output=True)
    return [s for t,s in read(out.read_bytes())[0][0] if t == 1]

records = []
for arch in expected:
    original = getattr(a,arch).read_bytes()
    assert sha(original) == expected[arch]
    original_roles, entries, endian, word = read(original)
    absent = bytearray(original)
    for t,v,pos in entries:
        if t == 14:
            struct.pack_into(endian+word,absent,pos,21)  # retain extent, remove only SONAME role
    cases = [('identity', original, ['--set-soname','libz.so.1'], 'libz.so.1', None),
             ('short', original, ['--set-soname','z.so'], 'z.so', None),
             ('long', original, ['--set-soname','libz-0123456789abcdef.so.1'], 'libz-0123456789abcdef.so.1', None),
             ('empty', original, ['--set-soname',''], '', None),
             ('stored', original, ['--set-soname','libc.so.6'], 'libc.so.6', None),
             ('absent', bytes(absent), ['--set-soname','z.so'], 'z.so', None),
             ('absent-empty', bytes(absent), ['--set-soname',''], '', None),
             ('combined', original, ['--set-soname','libz-0123456789abcdef.so.1','--set-rpath','$ORIGIN/../lib'], 'libz-0123456789abcdef.so.1',(29,'$ORIGIN/../lib')),
             ('combined-force', original, ['--set-soname','libz-0123456789abcdef.so.1','--force-rpath','--set-rpath','$ORIGIN/../lib'], 'libz-0123456789abcdef.so.1',(15,'$ORIGIN/../lib'))]
    for label, source, args, name, path in cases:
        src = a.work/(arch+'-'+label+'-source.so')
        src.write_bytes(source)
        before = read(source)[0]
        record = {'arch':arch,'label':label,'source':sha(source),'args':args,'tools':{}}
        for tool,exe in (('upstream',a.upstream),('lean',a.editor)):
            out = a.work/(arch+'-'+label+'-'+tool+'.so')
            proc = subprocess.run([exe,*args,'--output',out,src],capture_output=True)
            assert src.read_bytes() == source
            assert proc.returncode == 0, (arch,label,tool,proc.stderr)
            roles = read(out.read_bytes())[0]
            for old,new in zip(before,roles,strict=True):
                assert [s for t,s in new if t == 14][-1:] == [name]
                assert [r for r in old if r[0] not in (14,15,29)] == [r for r in new if r[0] not in (14,15,29)]
                assert [r for r in new if r[0] in (15,29)] == ([path] if path else [r for r in old if r[0] in (15,29)])
            if label == 'identity':
                assert out.read_bytes() == source
            result = {'status':proc.returncode,'sha256':sha(out.read_bytes()),'roles':roles}
            if arch == 'arm' and name:
                result['downstream_needed'] = needed_client(out)
                assert result['downstream_needed'] == [name]
            record['tools'][tool] = result
        records.append(record)
result = {'editor_sha256':sha(a.editor.read_bytes()),'upstream_sha256':sha(a.upstream.read_bytes()),
          'inputs':expected,'cases':records,'cases_passed':len(records),
          'tool_invocations':len(records)*2,'foreign_execution':'not attempted; ARM GNU ld link is a distinct external observation'}
(a.work/'results.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'cases_passed':len(records),'tool_invocations':len(records)*2,'report':str(a.work/'results.json')}))
