"""Preserve baseline zlib bytes and vary only owner PF_W, request and implementation."""
from pathlib import Path
import subprocess, struct, json, hashlib, argparse
cli=argparse.ArgumentParser()
for key in ('baseline','candidate','arm','s390x','native','work'):
    cli.add_argument('--'+key,required=True,type=Path)
args=cli.parse_args()
root = args.work.resolve()
root.mkdir(exist_ok=True)
def sha(data): return hashlib.sha256(data).hexdigest()
def run(argv): return subprocess.run(argv, capture_output=True)
editors = {'baseline': args.baseline.resolve(), 'candidate': args.candidate.resolve()}
assert {k:sha(v.read_bytes()) for k,v in editors.items()} == {'baseline':'6bac92f88244089447f354a1f4961ef95422b62010c07eb073695879becfa685','candidate':'e6a95c5e53d7ac2d6e7cd61bbf87c28d073f2b6939b3d6180b8ec97abaede9e0'}
def writable(data):
    b = bytearray(data)
    big = b[5] == 2
    wide = b[4] == 2
    e = '>' if big else '<'
    def get(off,fmt): return struct.unpack_from(e+fmt,b,off)[0]
    po = get(32 if wide else 28, 'Q' if wide else 'I')
    stride = get(54 if wide else 42,'H')
    count = get(56 if wide else 44,'H')
    ph = [po+i*stride for i in range(count)]
    dyn, = [p for p in ph if get(p,'I')==2]
    offset = lambda p: get(p+(8 if wide else 4),'Q' if wide else 'I')
    addr = lambda p: get(p+(16 if wide else 8),'Q' if wide else 'I')
    flen = lambda p: get(p+(32 if wide else 16),'Q' if wide else 'I')
    width=8 if wide else 4
    word='Q' if wide else 'I'
    pool, = [get(row+width,word) for row in range(offset(dyn),offset(dyn)+flen(dyn),width*2) if get(row,word)==5]
    owner, = [p for p in ph if get(p,'I')==1 and addr(p)<=pool<addr(p)+flen(p)]
    pos=owner+(4 if wide else 24)
    flags=get(pos,'I')
    assert flags&4 and not flags&2
    struct.pack_into(e+'I',b,pos,flags|2)
    return bytes(b),pos,flags
rows=[]
for arch in ['arm','s390x','native']:
    source = getattr(args,arch)
    original=source.read_bytes()
    if arch!='native':
        assert sha(original)=={'arm':'3be252240c726af7af9a54e385e660c6302e0d31610231340fa0da118efa252b','s390x':'fa0716c8ae604688134746e733229bfda395f48acab5c3b831fb13544396f8c2'}[arch]
    changed, pos, flags = writable(original)
    for mode, raw in [('original',original),('writable',changed)]:
        src=root/f'{arch}-{mode}-source.so';src.write_bytes(raw)
        for label,name in [('suffix','ibz.so.1'),('thin','1'),('fresh','libz-0123456789abcdef.so.1')]:
            for k,tool in editors.items():
                output=root/f'{arch}-{mode}-{label}-{k}.so'
                sentinel=b'ok unchanged destination\n'
                output.write_bytes(sentinel)
                cmd=[str(tool),'--set-soname',name,'--output',str(output),str(src)]
                res=run(cmd); assert src.read_bytes()==raw
                produced=output.read_bytes()
                if res.returncode: assert produced == sentinel, (arch,mode,label,k)
                rows.append(dict(arch=arch,mode=mode,request=name,tag=label,tool=k,source=sha(raw),programFlagWord=pos,originalFlags=flags,argv=cmd,status=res.returncode,stderr=res.stderr.decode(),out=sha(produced),size=len(produced)))
(root/'suffix-runs.json').write_text(json.dumps(rows,indent=2)+'\n')
for r in rows:
    print(r['arch'],r['mode'],r['tag'],r['tool'],r['status'],r['size'],r['stderr'][:90].strip())
