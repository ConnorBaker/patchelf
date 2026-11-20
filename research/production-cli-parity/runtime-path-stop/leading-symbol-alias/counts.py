"""Compare 31d2218a against the actual loaded SysV-counted symbols on Linux AArch64."""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

source, app, editor, lean, work = [Path(a).resolve() for a in sys.argv[1:]]
work.mkdir()
base = source.read_bytes()
sh = struct.unpack_from("<Q", base, 40)[0]
size, count = struct.unpack_from("<HH", base, 58)
sections = [sh + i*size for i in range(count)]
[sym] = [i for i in sections if struct.unpack_from("<I",base,i+4)[0] == 11]
[htable] = [i for i in sections if struct.unpack_from("<I",base,i+4)[0] == 5]


def run(*args):
    result = subprocess.run(args, capture_output=True, text=True, timeout=30)
    return [result.returncode,result.stdout.strip(),result.stderr.strip()]


report = {"source": hashlib.sha256(base).hexdigest(), "cases": {}}
for kind in ("original","one","zero","unassociated","unallocated","hidden-kind","missing-both"):
    b = bytearray(base)
    if kind in ("one","zero"):
        struct.pack_into("<Q",b,sym+32,24 if kind=="one" else 0)
    if kind in ("unassociated","unallocated"):
        struct.pack_into("<Q",b,sym+16,0)
    if kind=="unallocated":
        struct.pack_into("<Q",b,sym+8,0)
    if kind=="hidden-kind":
        struct.pack_into("<I",b,sym+4,1)
    if kind=="missing-both":
        b[sym:sym+size] = bytes(size)
        b[htable:htable+size] = bytes(size)
    src, dst = work/(kind+".so"), work/(kind+"-out.so")
    src.write_bytes(b)
    before = run(app,src)
    write = run(editor,"--remove-rpath","--output",dst,src)
    assert write[0]==0
    after = run(app,dst)
    assert before[:2] == [0,"count=2 ordinal=1 nameIndex=29 name=ion.so.1"]
    assert after[:2] == [0,"count=2 ordinal=1 nameIndex=14 name=l-observed-version.so.1"]
    query = run(lean,"--run",Path(__file__).with_name("CountComparison.lean"),src,dst)
    assert query[0]==0 and query[1].startswith("equal=" + ("false" if kind=="original" else "true"))
    report["cases"][kind] = dict(before=before,remove=write,after=after,query=query[1].splitlines(),
                                 input=hashlib.sha256(b).hexdigest(),output=hashlib.sha256(dst.read_bytes()).hexdigest())
print(json.dumps(report,indent=2))
