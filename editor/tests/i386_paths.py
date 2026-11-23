"""Exercise the shared readable allocation via the official Linux i386 executable."""
from hashlib import sha256
import os
from pathlib import Path
import shutil
import struct


def check(editor, work, run):
    w = work/'i386-paths'
    w.mkdir()
    src = Path(__file__).resolve().parents[2]/'tests/no-rpath-prebuild/no-rpath-i386'
    assert sha256(src.read_bytes()).hexdigest()=='abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70'
    interp = ['--set-interpreter','/lib/ld-linux-aarch64.so.1']
    path = ['--set-rpath','/foo:/bar:/xxxxxxxxxxxxxxx']
    args = [editor,'--page-size','4096']
    mid, end, both = (w/name for name in ('interp','sequential','both'))
    for original, flags, dest in [(src,interp,mid),(mid,path,end),(src,interp+path,both)]:
        run([*args,*flags,'--output',dest,original])
    for dest, name in [(mid,''),(end,path[1]),(both,path[1])]:
        assert run([editor,'--print-interpreter','--print-rpath','--print-needed',dest]).stdout==f'{interp[1]}\n{name}\nlibc.so.6\n'
        for flags in ('-rW','-VW','-nW','--dyn-syms'):
            assert run(['readelf',flags,dest]).stdout==run(['readelf',flags,src]).stdout

    # An existing suffix can be selected without growing .dynstr. Fresh bytes
    # use the final readable page until the next byte would cross its end.
    issued, sequential = w/'family-issued', w/'family-sequential'
    for request, count, size in [
        ('libc.so.6', 9, 8507), ('bc.so.6', 9, 8507), ('x'*9, 9, 8591),
        ('/'+'x'*3705, 9, 12288), ('/'+'x'*3706, 10, 16390),
    ]:
        flags = ['--set-rpath', request]
        run([*args, *interp, *flags, '--output', issued, src])
        run([*args, *flags, '--output', sequential, mid])
        # This exercises the tail allocator on the actual intermediate. The
        # compound request may realize the same names with a different layout.
        data = sequential.read_bytes()
        assert (struct.unpack_from('<H', data, 44)[0], len(data)) == (count, size)
        for out in (sequential, issued):
            readings = run([editor,'--print-interpreter','--print-rpath','--print-needed',out])
            assert readings.stdout == f'{interp[1]}\n{request}\nlibc.so.6\n'

    # Change the sole original REL to a base-relative pointer. main loads that
    # pointer and returns its first byte on the final, partly backed LOAD page.
    def headers(raw):
        pos = struct.unpack_from('<I',raw,28)[0]
        n = struct.unpack_from('<H',raw,44)[0]
        return list(struct.iter_unpack('<8I',raw[pos:pos+32*n]))
    b = bytearray(mid.read_bytes())
    last, = [p for p in headers(b) if p[0]==1 and p[6]==4 and p[1]+p[4]==len(b)]
    assert last[4]==last[5] and len(headers(end.read_bytes()))==len(headers(b))
    pos = last[2]+last[4]+1
    struct.pack_into('<II',b,0x298,0x08049650,8)
    struct.pack_into('<I',b,0x650,pos)
    b[0x320:0x329] = bytes.fromhex('a1 50 96 04 08 0f b6 00 c3')
    watched, refused = w/'watched', w/'refused'
    watched.write_bytes(b); watched.chmod(0o755)
    refused.write_bytes(b'prior')
    result = run([*args,*path,'--output',refused,watched],ok=False)
    assert result.returncode and refused.read_bytes()==b'prior'

    q = os.getenv('QEMU_I386') or shutil.which('qemu-i386')
    libs = Path(os.getenv('I386_SYSROOT','/usr/i686-linux-gnu'))/'lib'
    if not q or not all((libs/s).is_file() for s in ('ld-linux.so.2','libc.so.6')): return
    guest = w/'root'
    (guest/'lib').mkdir(parents=True)
    (guest/'foo').mkdir()
    shutil.copy2(libs/'ld-linux.so.2',guest/'lib/ld-linux-aarch64.so.1')
    shutil.copy2(libs/'libc.so.6',guest/'foo/libc.so.6')
    assert run([q,'-L',guest,both]).stdout=='Hello world\n'
    env = ['-E','LD_LIBRARY_PATH=/foo']
    assert run([q,'-L',guest,*env,mid]).stdout=='Hello world\n'
    assert run([q,'-L',guest,*env,watched]).stdout==''
    # An unchecked append exposes nonzero data at the enrolled address.
    damaged = w/'unchecked'
    damaged.write_bytes(b+b'\0X'); damaged.chmod(0o755)
    assert run([q,'-L',guest,*env,damaged],ok=False).returncode==ord('X')

    # This executable reads the low bit of e_phnum. Asking to print the old
    # interpreter during a successful edit must preserve its observed result.
    probe = bytearray(src.read_bytes())
    entry = struct.unpack_from('<I',probe,24)[0]
    loads = [p for p in headers(probe) if p[0] == 1]
    owner, = [p for p in loads if p[2] <= entry < p[2]+p[4]]
    head, = [p for p in loads if p[1] == 0 and p[4] >= 52]
    pos = owner[1]+entry-owner[2]
    code = b'\x0f\xb6\x1d'+struct.pack('<I',head[2]+44)+bytes.fromhex('83e301b801000000cd80')
    probe[pos:pos+len(code)] = code
    observed = w/'header-reader'
    observed.write_bytes(probe)
    observed.chmod(0o755)
    (guest/'lib/ld-linux.so.2').symlink_to('ld-linux-aarch64.so.1')
    source_exit = run([q,'-L',guest,*env,observed],ok=False).returncode
    assert source_exit == 0
    for flags in ([], ['--print-interpreter']):
        result = run([*args,*flags,*interp,'--set-rpath','/foo:'+'x'*3702,'--output',issued,observed])
        assert result.stdout == ('/lib/ld-linux.so.2\n' if flags else '')
        assert run([q,'-L',guest,issued],ok=False).returncode == source_exit
