"""Replay an ELF32 little-endian i386 counterexample to fixed allocation arity."""
from pathlib import Path
import argparse
import hashlib
import json
import runpy
import shutil
import struct
import subprocess
import tempfile

here = Path(__file__).resolve().parent
api = runpy.run_path(str(here / 'replay.py'))
E = api['Elf']
I = api['INTERP']
P = b'/' + b'x' * 3702 + b':/foo'

def rounded(n, alignment):
    return (n + alignment - 1) // alignment * alignment


def shift(src, name, pad_page=True, preserve_offset_byte=False, payload_at=None):
    """Grow the final writable LOAD while retaining its original address and table row."""
    elf = E(src)
    (pool, size), _ = elf.strings()
    raw = I + b'\0'
    stored = src[pool:pool+size].find(name+b'\0')
    payload = raw + (src[pool:pool+size]+name+b'\0' if stored < 0 else b'')
    (load_at, load), = [(at,r) for at,r in elf.programs if r[0] == 1 and r[6] & 2]
    past_file = load[1]+load[4]
    past_memory = load[1]+load[5]
    pos = rounded(past_memory,4096) if pad_page else past_memory
    if payload_at is not None:
        assert past_memory <= payload_at
        pos = payload_at
    va = load[2]+pos-load[1]
    assert all(r[3] == 0 or r[4]+r[5] <= past_file or r[1] == 8 for _,r in elf.sections)
    alignment = max(4,max(r[8] for _,r in elf.sections if r[4] >= past_file))
    used = pos-past_file+len(payload)
    advance = rounded(used,max(alignment,256) if preserve_offset_byte else alignment)
    out = bytearray(src[:past_file]+bytes(pos-past_file)+payload+bytes(advance-used)+src[past_file:])
    prog, _ = elf.program(3)
    sec, old = elf.section(b'.interp')
    string_sec, _ = elf.section(b'.dynstr')
    _, dynamic = elf.section(b'.dynamic')
    shoff = struct.unpack_from('<I',src,32)[0]
    assert shoff >= past_file
    struct.pack_into('<I',out,32,shoff+advance)
    for offset,row in elf.sections:
        if row[1] != 8 and row[4] >= past_file:
            struct.pack_into('<I',out,offset+advance+16,row[4]+advance)
    for field in [16,20]:
        struct.pack_into('<I',out,load_at+field,pos+len(payload)-load[1])
    struct.pack_into('<5I',out,prog+4,pos,va,va,len(raw),len(raw))
    struct.pack_into('<3I',out,sec+advance+12,va,pos,len(raw))
    out[old[4]:old[4]+old[5]] = bytes(old[5])
    if stored < 0:
        struct.pack_into('<3I',out,string_sec+advance+12,va+len(raw),pos+len(raw),len(payload)-len(raw))
    rows = [(29,size if stored < 0 else stored)]
    for tag,value in struct.iter_unpack('<II',src[dynamic[4]:dynamic[4]+dynamic[5]]):
        if stored < 0 and tag in (5,10):
            value = va+len(raw) if tag == 5 else len(payload)-len(raw)
        rows.append((tag,value))
        if tag == 0:
            break
    packed = b''.join(struct.pack('<II',*row) for row in rows)
    assert len(packed) <= dynamic[5]
    out[dynamic[4]:dynamic[4]+len(packed)] = packed
    return bytes(out)


def replace_entry(src, code):
    data = bytearray(src)
    entry = E(src).affine(struct.unpack_from('<I',src,24)[0],len(code))
    data[entry:entry+len(code)] = code
    return bytes(data)


def byte_reader(src, va):
    return replace_entry(src,b'\x0f\xb6\x1d'+struct.pack('<I',va)+b'\xb8\x01\0\0\0\xcd\x80')


def all_three(src):
    # Compare the full 16-bit e_phnum, low byte of e_shoff and first byte beyond the original BSS.
    code = bytearray()
    jumps = []
    for op,address,value in [(b'\x66\x83',0x804802c,8),(b'\x80',0x8048020,src[32]),(b'\x80',0x804965c,0)]:
        code.extend(op+b'\x3d'+struct.pack('<I',address)+bytes([value])+b'\x75\x00')
        jumps.append(len(code)-1)
    complete = b'\xb8\x01\x00\x00\x00\xcd\x80'
    success = b'\xbb\x00\x00\x00\x00'+complete
    failure = b'\xbb\x01\x00\x00\x00'+complete
    for jump in jumps:
        code[jump] = len(code)+len(success)-jump-1
    return replace_entry(src,code+success+failure)


def enroll(data):
    b = bytearray(data)
    _, symtab = E(b).section(b'.symtab')
    for i,address,width in [(37,0x804802c,2),(42,0x8048020,1),(44,0x804965c,1)]:
        pos = symtab[4]+16*i
        assert b[pos+12] == 1 and int.from_bytes(b[pos+8:pos+12],'little') == 0
        struct.pack_into('<II',b,pos+4,address,width)
        struct.pack_into('<H',b,pos+14,0xfff1)
    return bytes(b)


def replay(work, editor, qemu, loader, libc):
    assert hashlib.sha256(editor.read_bytes()).hexdigest() == '19d131f2c6fe680714cd17bff5c567dad9bad2585b31f5b1b39769657d2dc276'
    original = (here.parents[4] / 'tests/no-rpath-prebuild/no-rpath-i386').read_bytes()
    guest = work/'root'
    (guest/'lib').mkdir(parents=True)
    (guest/'foo').mkdir()
    for name in ['ld-linux.so.2',I.decode().split('/')[-1]]:
        shutil.copy2(loader,guest/'lib'/name)
    shutil.copy2(libc,guest/'foo/libc.so.6')
    file, output = work/'input', work/'out'
    report = {}
    for label,data in [
        ('stock',original),('count',byte_reader(original,0x804802c)),
        ('shoff-low',byte_reader(original,0x8048020)),('shoff-next',byte_reader(original,0x8048021)),
        ('bss',byte_reader(original,0x8049658)),('past-bss',byte_reader(original,0x804965c)),
        ('three',all_three(original)),('three-enrolled',enroll(all_three(original))),
    ]:
        file.write_bytes(data)
        file.chmod(0o755)
        output.write_bytes(b'keep')
        before = subprocess.run([editor,'--page-size','4096','--set-interpreter',I,'--set-rpath',P,
                                 '--output',output,file],capture_output=True)
        assert before.stdout == b''
        choices = {'original':data, 'one':api['joint'](data,P),
                   'bss-only':shift(data,P,False), 'page':shift(data,P), 'padded':shift(data,P,True,True)}
        observations = {}
        if before.returncode == 0:
            choices['selected'] = output.read_bytes()
        else:
            assert label == 'three-enrolled' and before.returncode == 1 and output.read_bytes() == b'keep'
            observations['selected'] = {'refusal':before.stderr.decode().strip()}
        for family,raw in choices.items():
            output.write_bytes(raw)
            output.chmod(0o755)
            out = E(raw)
            if family != 'original':
                assert out.interp() == I and out.strings()[1] == [(29,P.decode()),(1,'libc.so.6')]
                r = subprocess.run([editor,'--print-interpreter','--print-rpath','--print-needed',output],
                                   capture_output=True)
                assert r.returncode == 0 and r.stdout == I+b'\n'+P+b'\nlibc.so.6\n'
            if label == 'three-enrolled':
                st = out.section(b'.symtab')[1][4]
                for i,addr,width in [(37,0x804802c,2),(42,0x8048020,1),(44,0x804965c,1)]:
                    at = st+16*i
                    assert struct.unpack_from('<II',raw,at+4) == (addr,width)
                    assert raw[at+12] == 1 and struct.unpack_from('<H',raw,at+14)[0] == 0xfff1
            env = ['-E','LD_LIBRARY_PATH=/foo'] if family=='original' else []
            run = subprocess.run([qemu,'-L',guest,*env,output],capture_output=True)
            assert run.stderr == b'' and run.stdout == (b'Hello world\n' if label=='stock' else b'')
            observations[family] = dict(size=len(raw),sha256=hashlib.sha256(raw).hexdigest(),
                                         headers=len(out.programs),exit=run.returncode)
        report[label] = observations
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    for name in ('editor','qemu','loader','libc'):
        parser.add_argument(name,type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='registered-header-') as work:
        report = replay(Path(work),args.editor,args.qemu,args.loader,args.libc)
    print(json.dumps(report,indent=2))
