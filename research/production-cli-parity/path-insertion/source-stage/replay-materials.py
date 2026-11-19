"""Exercise source-qualified Materials on pinned installed ELF64 inputs and a one-field control."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

def run(args):
    cases = []
    def check(path, expected, accept):
        cmd = [args.lean, '-DwarningAsError=true', '-DmaxHeartbeats=200000', '--run',
               str(Path(__file__).with_name('MaterialWitness.lean')), str(path), '$ORIGIN/lib']
        p = subprocess.run(cmd, text=True, capture_output=True)
        result = (p.stdout+p.stderr).strip()
        assert (p.returncode == 0) == accept and result == expected, (result, expected)
        cases.append(dict(file=path.name, sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                          request='$ORIGIN/lib', exit=p.returncode, result=result))
    for file, count, refs, off, size in [('true',27,2,17148,621), ('apt',31,6,9761,1715)]:
        check(args.system/file,
              f'source Materials: old={count} refs={refs} poolSection=6 off={off} va={off} poolBytes={size} PT_DYNAMIC=4 poolLOAD=2 dynamicLOAD=3', True)
    data = bytearray((args.system/'true').read_bytes())
    phoff = struct.unpack_from('<Q',data,32)[0]
    phsize, count = struct.unpack_from('<HH',data,54)
    (dyn,) = [off for i in range(count) if data[(off:=phoff+i*phsize):off+4] == (2).to_bytes(4,'little')]
    start, size = (struct.unpack_from('<Q',data,dyn+i)[0] for i in (8,32))
    first = next(i for i in range(start,start+size,16) if data[i:i+8] == bytes(8))
    following = first+16
    assert following+16 <= start+size and data[following:following+8] == bytes(8)
    struct.pack_into('<Q',data,following,21)
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/'true-occupied-following-slot'
        path.write_bytes(data)
        check(path,'uncaught exception: next terminator',False)
    return dict(cases=cases, negative=dict(changed_file_offset=following, original_tag=0, new_tag=21))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--lean',required=True)
    p.add_argument('--system',type=Path,default=Path('/usr/bin'))
    print(json.dumps(run(p.parse_args()),indent=2))
