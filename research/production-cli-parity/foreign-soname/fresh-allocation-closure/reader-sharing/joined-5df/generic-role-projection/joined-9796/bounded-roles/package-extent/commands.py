import argparse
import hashlib
import json
import subprocess
import struct
from read import inspect
from pathlib import Path

p = argparse.ArgumentParser()
for name in ('cli','package','provider_world','out'):
    p.add_argument('--'+name.replace('_','-'), type=Path, required=True)
args = p.parse_args()
out = args.out.resolve()
out.mkdir()
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def invoke(argv):
    result = subprocess.run(argv, cwd=args.provider_world, capture_output=True)
    return {'status':result.returncode, 'stdout':result.stdout.decode().strip(), 'stderr':result.stderr.decode().strip()}
request = 'GLIBCXX_3.4.32'
report = {'cli':digest(args.cli), 'request':request,
          'provider':digest(args.provider_world/request/'libapt-private.so.0.0'), 'cases':{}}
raw = args.package.read_bytes()
assert hashlib.sha256(raw).hexdigest() == '83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
assert struct.unpack_from('<QQ',raw,64720) == (10,1703)
def observe(path):
    r = inspect(path)
    return {k:r[k] for k in ('linked_pool','runtime_pool','ordered_values_sha256','summary')}
for n in (1702,1703,1704):
    src = out / str(n)
    data = bytearray(raw)
    struct.pack_into('<Q',data,64728,n)
    src.write_bytes(data)
    src.chmod(0o755)
    steps=report['cases'][n]=[{'input':digest(src), 'meaning':observe(src)}]
    for repeat in range(2):
        dest=out/f'{n}-{repeat+1}'
        cmd=invoke([args.cli,'--set-rpath',request,'--output',dest,src])
        entry={'command':cmd}
        steps.append(entry)
        if cmd['status']:
            break
        guest=invoke([dest,'--version'])
        assert guest['status']==0
        entry.update(sha256=digest(dest), size=dest.stat().st_size, meaning=observe(dest),
                     guest=guest['stdout'].splitlines()[0], printer=invoke([args.cli,'--print-rpath',dest]))
        src=dest
(out/'results.json').write_text(json.dumps(report,indent=2)+'\n')
