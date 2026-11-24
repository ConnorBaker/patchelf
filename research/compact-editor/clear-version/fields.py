"""Check GNU ELF32/64 in both byte orders and a loaded byte alias on native ELF64LE."""
import ctypes
import struct
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'editor/tests'))
from comparison import library, run, sections
from rename import symbol_names


def check(reference, candidate, d):
    def clear(tool, src, dst):
        return run([tool,'--clear-symbol-version','version_target','--output',dst,src],ok=False)
    asm, obj, versions = d/'lib.s', d/'lib.o', d/'versions'
    asm.write_text('.globl version_target\n.type version_target,%function\nversion_target:\n mov w0,37\n ret\n')
    versions.write_text('V1 { global: version_target; watched; local: *; };')
    for wide, endian, em in [(0,'EL','32'),(0,'EB','32b'),(1,'EL',''),(1,'EB','b')]:
        src = d/f'source-{wide}-{endian}'
        run(['as','-mabi='+('lp64' if wide else 'ilp32'),'-'+endian,'-o',obj,asm])
        run(['ld','-m','aarch64linux'+em,'-shared','--version-script='+str(versions),'-o',src,obj])
        a,b = d/'reference',d/'candidate'
        for tool,dst in [(reference,a),(candidate,b)]:
            assert clear(tool,src,dst).returncode == 0
        assert a.read_bytes() == b.read_bytes() != src.read_bytes()
        assert sum(x != y for x,y in zip(src.read_bytes(),b.read_bytes())) == 1
    src = d/'native.so'
    library(src,'int version_target(void){return 37;} unsigned char watched=77;',
            '-Wl,--hash-style=gnu,--version-script='+str(versions))
    original = src.read_bytes()
    names = symbol_names(src,sections)
    _,_,rows = sections(original)
    syms = next(r for r in rows if r[1] == 11)
    vers = next(r for r in rows if r[1] == 0x6fffffff)
    v = names.index('version_target')
    word = vers[4]+2*v
    assert original[word:word+2] == b'\x02\0'
    watcher = syms[4]+syms[9]*names.index('watched')
    # Alter only the GNU hash chain of the independent export. The selected
    # function remains callable and manual ordinal version inspection is valid.
    gh = next(r for r in rows if r[1] == 0x6ffffff6)
    buckets,first,bloom,_ = struct.unpack_from('<4I',original,gh[4])
    damaged = bytearray(original)
    damaged[gh[4]+16+8*bloom+4*(buckets+names.index('watched')-first)+3] ^= 128
    hidden, out = d/'unindexed.so',d/'unindexed-clear.so'
    hidden.write_bytes(damaged)
    assert clear(candidate,hidden,out).returncode == 0
    expected = damaged.copy()
    expected[word] = 1
    assert out.read_bytes() == expected
    for path in (hidden,out):
        h = ctypes.CDLL(str(path))
        assert h.version_target() == 37
        try:
            ctypes.c_ubyte.in_dll(h,'watched')
        except ValueError:
            pass
        else:
            raise AssertionError('unrelated export unexpectedly reachable')
    def observe(f):
        handle = ctypes.CDLL(str(f))
        return handle.version_target(), ctypes.c_ubyte.in_dll(handle,'watched').value
    for byte in (0,1):
        src,dst = d/f'watch-{byte}.so',d/f'out-{byte}.so'
        changed = bytearray(original)
        struct.pack_into('<HQ',changed,watcher+6,rows.index(vers),vers[3]+2*v+byte)
        src.write_bytes(changed)
        old = observe(src)
        assert old == (37,original[word+byte])
        dst.write_bytes(b'prior destination')
        result = clear(candidate,src,dst)
        if byte == 0:
            assert result.returncode and 'observed storage' in result.stderr and dst.read_bytes() == b'prior destination'
        else:
            assert result.returncode == 0 and observe(dst) == old
            expected = bytearray(changed)
            expected[word] = 1
            assert dst.read_bytes() == expected
        upstream = d/f'upstream-{byte}.so'
        assert clear(reference,src,upstream).returncode == 0
        assert observe(upstream) == (37,1 if byte == 0 else 0)


if __name__ == '__main__':
    with TemporaryDirectory(prefix='clear-ordinal-fields-') as tmp:
        check(*(Path(p).resolve() for p in sys.argv[1:]),Path(tmp))
    print('Four file formats and both live object aliases passed.')
