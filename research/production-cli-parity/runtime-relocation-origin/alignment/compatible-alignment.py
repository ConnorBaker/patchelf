"""Move an AArch64 alternate packed table one byte within its reserve."""
from hashlib import sha256
from pathlib import Path
import json
import os
import struct
import subprocess
import sys

binary, fixture, dest = [Path(p).resolve() for p in sys.argv[1:]]
dest.mkdir(exist_ok=False)
def coordinates(blob):
    base, = struct.unpack_from('<Q', blob, 40)
    step, n = struct.unpack_from('<HH', blob, 58)
    secs = [struct.unpack_from('<IIQQQQIIQQ', blob, base+i*step) for i in range(n)]
    [dynamic] = [s for s in secs if s[1] == 6]
    tags = {struct.unpack_from('<Q', blob, j)[0]: j+8 for j in range(dynamic[4],dynamic[4]+dynamic[5],16)}
    va, = struct.unpack_from('<Q',blob,tags[36])
    size, = struct.unpack_from('<Q',blob,tags[35])
    [owner] = [s for s in secs if s[1] != 8 and s[2]&2 and s[3] <= va and va+size < s[3]+s[5]]
    return tags[36], va, size, owner[4]+va-owner[3]
src = bytearray(fixture.read_bytes())
pointer, va, size, start = coordinates(src)
assert va % 8 == 0
src[start+1:start+1+size] = src[start:start+size]
struct.pack_into('<Q', src, pointer, va+1)
source, target = dest/'unaligned', dest/'edited'
source.write_bytes(src)
source.chmod(0o755)
subprocess.run([binary, '--set-rpath', '$ORIGIN/lib', '--output', target, source], check=True)
out = target.read_bytes()
_, endva, n, pos = coordinates(out)
assert n == size and out[pos:pos+n] == src[start+1:start+1+size]
codes = [subprocess.run([p], env={**os.environ, 'LD_LIBRARY_PATH': str(fixture.parent)}).returncode for p in (source,target)]
assert codes == [11,11] and endva % 8 != 0
print(json.dumps(dict(binary=sha256(binary.read_bytes()).hexdigest(), fixture=sha256(fixture.read_bytes()).hexdigest(),
                      source=va+1, target=endva, native=codes, size=n),indent=2))
