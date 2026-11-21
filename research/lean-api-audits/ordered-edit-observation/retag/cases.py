"""Generate duplicate and equal-ordinal controls from the same pristine upstream amd64 executable."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
import struct
import subprocess
from hashlib import sha256

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from replay import CXX, SOURCE, FIXTURE, REV, dynamic

work, cpp, repo = map(Path, sys.argv[1:])
assert sha256(cpp.read_bytes()).hexdigest() == CXX
src = work / 'source'
src.write_bytes(subprocess.check_output(['git', '-C', repo, 'show', REV + ':' + FIXTURE]))
assert sha256(src.read_bytes()).hexdigest() == SOURCE
base = work / 'base'
path = '$ORIGIN/a'
subprocess.run([cpp,'--add-needed','libfoo.so','--set-rpath',path,'--output',base,src], check=True)
first, elected, *_ = dynamic(base)[0]
assert first[:2] == (1, 'libfoo.so') and elected[:2] == (29, path)
for mode in ('distinct', 'same', 'shared'):
    buf = bytearray(base.read_bytes())
    struct.pack_into('<qQ',buf,first[3],29,elected[2] if mode == 'same' else first[2])
    if mode == 'shared':
        # Active libc remains intact. An otherwise zero physical slot after DT_NULL shares the elected suffix.
        off = elected[3] + 16
        while struct.unpack_from('<q',buf,off)[0] != 0:
            off += 16
        assert buf[off+16:off+32] == bytes(16)
        struct.pack_into('<qQ',buf,off+16,1,elected[2]+1)
    original = work / mode
    out = work / (mode+'.cpp')
    original.write_bytes(buf)
    subprocess.run([cpp,'--force-rpath','--set-rpath',path,'--output',out,original], check=True)
    assert [(r[0],r[1]) for r in dynamic(out)[0]][:2] == [(29,path if mode=='same' else 'libfoo.so'),(15,path)]
