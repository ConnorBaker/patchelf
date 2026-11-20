"""An actual ELF symbol version shares the discarded suffix of a non-UTF-8 RUNPATH."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess

def sha(data):
    return hashlib.sha256(data).hexdigest()

def inspect(raw):
    raw=bytes(raw)
    _, _, _, _, _, section_offset, _, _, _, _, stride, count, names_index = struct.unpack_from('<HHIQQQIHHHHHH', raw, 16)
    sections = [struct.unpack_from('<IIQQQQIIQQ', raw, section_offset + i*stride) for i in range(count)]
    names = sections[names_index]
    names_bytes = raw[names[4]:names[4]+names[5]]
    by_name = {names_bytes[row[0]:names_bytes.index(0,row[0])]:row for row in sections}
    defs, pool, dyn = [by_name[n] for n in (b'.gnu.version_d', b'.dynstr', b'.dynamic')]
    string = lambda i: raw[pool[4]+i:raw.index(0,pool[4]+i)]
    paths, needed, selected = [], [], []
    for pos in range(dyn[4], dyn[4]+dyn[5],16):
        tag, val = struct.unpack_from('<QQ',raw,pos)
        if tag == 0: break
        if tag in (15,29): paths.append((val,string(val)))
        if tag == 1: needed.append(string(val))
    pos = defs[4]
    while True:
        _, _, _, n, _, aux, nxt = struct.unpack_from('<HHHHIII', raw,pos)
        a = pos + aux
        for _ in range(n):
            name, advance = struct.unpack_from('<II',raw,a)
            selected.append((a,name,string(name)))
            a += advance
        if not nxt: break
        pos += nxt
    return paths,needed,selected

def version_call(path):
    lib = ctypes.CDLL(os.fsencode(path))
    system = ctypes.CDLL(None)
    system.dlvsym.restype=ctypes.c_void_p
    system.dlvsym.argtypes=[ctypes.c_void_p,ctypes.c_char_p,ctypes.c_char_p]
    addr=system.dlvsym(lib._handle,b'exported',b'VER_ALIAS')
    return ctypes.CFUNCTYPE(ctypes.c_int)(addr)() if addr else None

def prepare(work):
    work.mkdir()
    libdir=os.fsencode(work)+b'/active-\xff'
    os.mkdir(libdir)
    mapped_files = [line.split()[-1] for line in Path('/proc/self/maps').read_text().splitlines()]
    original_lib = next(Path(f) for f in mapped_files if f.endswith('/libc.so.6'))
    os.symlink(os.fsencode(original_lib),libdir+b'/libc.so.6')
    path=libdir+b':/nix/store/'+b'9'*32+b'-obsolete/lib/VER_ALIAS'
    (work/'source.c').write_text('int exported(void){return 46;}\n')
    (work/'versions.map').write_text('VER_ALIAS { global: exported; local: *; };\n')
    base=work/'base.so'
    subprocess.run([b'cc',b'-shared',b'-fPIC',os.fsencode(work/'source.c'),b'-Wl,--no-as-needed',b'-lc',b'-Wl,--version-script='+os.fsencode(work/'versions.map'),b'-Wl,-rpath,'+path,b'-o',os.fsencode(base)],check=True)
    raw=bytearray(base.read_bytes())
    paths,needed,refs=inspect(raw)
    assert paths[0][1]==path and needed==[b'libc.so.6']
    field=next(a for a,_,name in refs if name==b'VER_ALIAS')
    alias=paths[0][0]+len(path)-len(b'VER_ALIAS')
    struct.pack_into('<I',raw,field,alias)
    source=work/'source.so';source.write_bytes(raw)
    assert version_call(source)==46
    return source

def run(program,source,target):
    before=source.read_bytes()
    if target.exists():raise FileExistsError(target)
    result=subprocess.run([program,'--shrink-rpath','--output',target,source],capture_output=True)
    rec=dict(writer_sha256=sha(program.read_bytes()),source_sha256=sha(before),exit=result.returncode,stderr=result.stderr.decode('utf-8','backslashreplace'),output_exists=target.is_file())
    assert source.read_bytes()==before
    if target.exists():
        raw=target.read_bytes();paths,needed,defs=inspect(raw)
        rec.update(output_sha256=sha(raw),paths=[t.hex() for _,t in paths],names=[t.hex() for _,_,t in defs],obsolete_marker=b'9'*32 in raw,exported=version_call(target))
    return rec
if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('action',choices=['prepare','run'])
    cli.add_argument('source',type=Path)
    cli.add_argument('writer',type=Path,nargs='?')
    cli.add_argument('target',type=Path,nargs='?')
    args=cli.parse_args()
    if args.action=='prepare': print(prepare(args.source.resolve()))
    else: print(json.dumps(run(args.writer.resolve(),args.source.resolve(),args.target.resolve()),indent=2))
