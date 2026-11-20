#!/usr/bin/env python3
"""Replay source cache policy; no loader execution or private build paths."""
import argparse, hashlib, json, os, pathlib, struct, subprocess
p = argparse.ArgumentParser()
for key in ('cached','lean','imports','base','candidate','upstream','out'):
    p.add_argument('--'+key, required=True)
a = p.parse_args()
here = pathlib.Path(__file__).resolve().parent
out = pathlib.Path(a.out).resolve()
out.mkdir(parents=True, exist_ok=False)
def sha(b): return hashlib.sha256(b).hexdigest()
def run(cmd, env=None):
    r = subprocess.run([str(x) for x in cmd], env=env, capture_output=True, text=True)
    assert r.returncode == 0, (cmd, r.returncode, r.stdout, r.stderr)
    return {'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr}
env = os.environ.copy()
env['LEAN_PATH'] = a.imports
cached = pathlib.Path(a.cached).resolve()
original = cached.read_bytes()
assert sha(original) == '24cb0536588abe3419cfff2feba56ca233de5c9ffb1ffc093a426dd4a19eee5f'
pathless = out/'pathless'
construction = run([a.lean,'--run',here.parent/'RemovalProbe.lean',cached,pathless],env)
src = pathless.read_bytes()
assert sha(src) == '1ab3bf014dcd638dc771f6f884d112b600a5b6c689a3d462abca885e947e8fca'
assert src[:6] == b'\x7fELF\x02\x01'
phoff = struct.unpack_from('<Q',src,32)[0]
stride,count = struct.unpack_from('<HH',src,54)
shoff = struct.unpack_from('<Q',src,40)[0]
shstride,shcount,shstr = struct.unpack_from('<HHH',src,58)
strings = struct.unpack_from('<Q',src,shoff+shstr*shstride+24)[0]
notes=[]
for i in range(shcount):
    pos=shoff+i*shstride
    namepos=strings+struct.unpack_from('<I',src,pos)[0]
    name=src[namepos:src.index(0,namepos)]
    if name==b'.note.nixos.ldcache':
        notes.append((namepos,struct.unpack_from('<Q',src,pos+24)[0]))
assert len(notes)==1
namepos,noteoff=notes[0]
programs=[phoff+i*stride for i in range(count) if struct.unpack_from('<I',src,phoff+i*stride)[0]==4 and struct.unpack_from('<Q',src,phoff+i*stride+8)[0]==noteoff]
assert len(programs)==1
runtime=bytearray(src); runtime[namepos+1:namepos+5]=b'NOTE'
named=bytearray(src); struct.pack_into('<I',named,programs[0],0)
exes={k:pathlib.Path(getattr(a,k)).resolve() for k in ('base','candidate','upstream')}
hashes={k:sha(v.read_bytes()) for k,v in exes.items()}
records=[]
for mode,data in [('both',src),('runtime',runtime),('named',named)]:
    source=out/(mode+'.source');source.write_bytes(data)
    readings={'source':run([a.lean,'--run',here/'CacheObservation.lean',source],env)}
    emitted={}
    for key,exe in exes.items():
        dest=out/(mode+'.'+key); dest.write_bytes(b'sentinel')
        result=run([exe,'--remove-rpath','--output',dest,source])
        value=dest.read_bytes(); assert value!=b'sentinel' and source.read_bytes()==data
        emitted[key]=value
        result.update(executable=key,source_sha256=sha(data),output_sha256=sha(value),byte_identity=value==data)
        records.append(dict(mode=mode,**result))
        readings[key]=run([a.lean,'--run',here/'CacheObservation.lean',dest],env)
    assert emitted['candidate']==emitted['base'],mode
    assert emitted['base']!=data
    assert (emitted['upstream']==data)==(mode=='runtime')
    (out/(mode+'-observations.json')).write_text(json.dumps(readings,indent=2)+'\n')
assert cached.read_bytes()==original
assert all(sha(v.read_bytes())==hashes[k] for k,v in exes.items())
(out/'report.json').write_text(json.dumps({'original_sha256':sha(original),'construction':construction,'executables':hashes,'results':records,'scope':'No native loader execution; actual cache and numeric readers separately reopened every file.'},indent=2)+'\n')
print('Nine cache-policy commands and twelve fresh file observations passed')
