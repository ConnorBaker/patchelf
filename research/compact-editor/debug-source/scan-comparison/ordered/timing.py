"""Run the same public command on GNU packages at different sizes and stop ordinals."""
from pathlib import Path
import hashlib
import random
import statistics
import struct
import subprocess
import sys
import time

TOOLS = ['baseline', 'dense', 'stream']
ORDER = random.Random(771)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def dynamic(data):
    assert data[4:6] == b'\x02\x01'
    phoff, = struct.unpack_from('<Q', data, 32)
    stride, count = struct.unpack_from('<HH', data, 54)
    areas = []
    for i in range(count):
        kind, _, pos, _, _, size, _, _ = struct.unpack_from('<IIQQQQQQ', data, phoff+i*stride)
        if kind == 2:
            areas.append((pos, size))
    (start, size), = areas
    for i in range(size//16):
        tag, value = struct.unpack_from('<QQ',data,start+16*i)
        if tag == 0:
            return start, size, i, value
    raise AssertionError('unterminated fixture')

def check_consumer(kind, file):
    if kind == 'app':
        assert subprocess.check_output([file.resolve()]) == b'relocated\n'
    else:
        code = 'import ctypes,sys; assert ctypes.CDLL(sys.argv[1]).answer() == 37'
        subprocess.run([sys.executable, '-c', code, str(file.resolve())], check=True)

def compare(kind, source):
    before = digest(source)
    original = source.read_bytes()
    pos, size, stop, value = dynamic(original)
    check_consumer(kind, source)
    elapsed = {t: [] for t in TOOLS}
    rss = {t: [] for t in TOOLS}
    observed = {}
    for repeat in range(8):
        order = TOOLS[:]
        ORDER.shuffle(order)
        for tool in order:
            out = Path(f'{source.name}-{tool}')
            args = ['/usr/bin/time','-f','%M','-o','rss','./'+tool,
                    '--add-debug-tag','--output',str(out),str(source)]
            start = time.perf_counter()
            result = subprocess.run(args,check=True,capture_output=True)
            duration = time.perf_counter()-start
            if repeat:
                elapsed[tool].append(duration)
                rss[tool].append(int(Path('rss').read_text()))
            observation = digest(out), result.stdout, result.stderr
            if repeat == 0:
                check_consumer(kind, out)
                new = out.read_bytes()
                if kind == 'app':
                    assert new == original
                else:
                    assert dynamic(new) == (pos,size,stop+1,value)
                    assert new[pos:pos+16] == struct.pack('<QQ',21,0)
                    assert new[pos+16:pos+16*(stop+2)] == original[pos:pos+16*(stop+1)]
                observed[tool] = observation
            assert observed[tool] == observation
    assert digest(source) == before and len(set(observed.values())) == 1
    readings = [f'{t} {statistics.median(elapsed[t])*1000:.2f}ms {statistics.median(rss[t]):.0f}KiB' for t in TOOLS]
    print(source.name, 'bytes',size,'stop',stop, 'changed', before != observed['baseline'][0], *readings, flush=True)

for kind in ['app','lib']:
    for spare in [8,65536,262144]:
        src=Path(kind+str(spare)+('.so' if kind == 'lib' else ''))
        compare(kind, src)

wide=Path('app65536').read_bytes()
pos, size, first, _ = dynamic(wide)
late=bytearray(wide)
last=size//16-1
for j in range(first,last):
    struct.pack_into('<QQ',late,pos+j*16,24,0)  # DT_BIND_NOW
p=Path('app65536-late')
p.write_bytes(late)
p.chmod(0o755)
compare('app',p)
