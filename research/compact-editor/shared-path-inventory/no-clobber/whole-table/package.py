"""Build a self-reading GNU library with two resident dynamic-string requests."""
from pathlib import Path
import struct
import subprocess

HERE = Path(__file__).resolve().parent

def section(data, kind):
    directory = struct.unpack_from('<Q', data, 40)[0]
    stride, count = struct.unpack_from('<HH', data, 58)
    rows = [struct.unpack_from('<IIQQQQIIQQ',data,directory+i*stride) for i in range(count)]
    return rows, next(r for r in rows if r[1] == kind)

def stopped(data, pos):
    end = pos
    while struct.unpack_from('<Q', data, end)[0]:
        end += 16
    return end + 16

def provider(directory, name, value):
    subprocess.run(['cc','-shared','-fPIC','-x','c','-',f'-Wl,-soname,{name}',
                    '-Wl,--build-id=none','-o',directory/name],
                   input=f'int extra_answer(void) {{return {value};}}\n'.encode(),check=True)

def build(directory, competing=False, first=False):
    provider(directory, 'libextra.so', 61)
    if competing:
        provider(directory, 'libearlier.so', 17)
    src = directory/'original.so'
    offset, length, string_row = 0, 16, 0
    for attempt in range(4):
        subprocess.run(['cc','-fuse-ld=bfd','-O2','-fPIC','-shared','-Wl,--build-id=none',
                        '-Wl,-z,relro','-Wl,-rpath,$ORIGIN',f'-DOFFSET={offset}',f'-DLENGTH={length}',f'-DSTRING_ROW={string_row}',
                        HERE/'library.c',*(['-DOBSERVE_FIRST'] if first else []),*(['-DLINK_PROVIDER','-L'+str(directory),'-learlier'] if competing else []),
                        '-ldl','-o',src],check=True)
        data = bytearray(src.read_bytes())
        rows, dyn = section(data,6)
        actual = dyn[4]
        end = stopped(data,actual)
        string = next(i for i, (t,_) in enumerate(struct.iter_unpack('<QQ', data[actual:end])) if t == 5)
        if (actual, end-actual, string) == (offset, length, string_row):
            break
        offset, length, string_row = actual, end-actual, string
    else:
        raise AssertionError('link-dependent file offsets did not converge')
    assert end+16<=actual+dyn[5]
    struct.pack_into('<QQQ',data,end-8,133,77,99)
    src.write_bytes(data)
    pool = rows[dyn[6]]
    spellings = data[pool[4]:pool[4]+pool[5]]
    return src, offset, length, [spellings.index(b'libnewname.so.1\0'), spellings.index(b'libextra.so\0')]
