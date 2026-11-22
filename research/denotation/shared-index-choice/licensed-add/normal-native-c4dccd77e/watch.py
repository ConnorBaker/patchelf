from paired import *
import runpy,struct,ctypes
R=r/'research/denotation/shared-index-choice'
gen=runpy.run_path(str(R/'licensed-add/replay.py'))
parent=gen['PARENT']
w=d/'watches'
w.mkdir(exist_ok=True)
inputs={f'{kind}-{bool(entry)}-{hide}':src for kind,entry,hide,src in parent['sources'](w)}
gen['extra'](w,inputs)
for key in ['client.so-True-False','client.so-False-False']:
 for delta,size in [(1,1),(2,1),(0,2)]:
  src=inputs[key];data=bytearray(src.read_bytes());secs=parent['FIX']['sections'](data)
  for table in ('.dynsym','.symtab'):
   tab=secs[table][2];names=next(hh[4] for i,_,hh in secs.values() if i==tab[6])
   for off in range(tab[4],tab[4]+tab[5],tab[9]):
    a=names+struct.unpack_from('<I',data,off)[0]
    if data[a:data.index(0,a)]==b'watch':
     struct.pack_into('<QQ',data,off+8,struct.unpack_from('<Q',data,off+8)[0]+delta,size)
     break
   else:raise AssertionError(table)
  k=f'{key}-watch-{delta}-{size}';f=w/k;f.write_bytes(data);inputs[k]=f
label=sys.argv[1];editor={'a2d8':selected,'upstream':kit.REFERENCE,'candidate':ed}[label]
z={}
for key,src in [*inputs.items(),('absent',inputs['path-True-False'])]:
 original=src.read_bytes();dest=w/(key+'.'+label);dest.write_bytes(b'sentinel');dest.chmod(0o640);t=dest.stat()
 q=sp.run([editor,'--add-rpath','missing' if key=='absent' else 'x','--output',dest,src],capture_output=True)
 b=dest.read_bytes();v=dict(original=h(original),sourceGuest=parent['guest'](src),sourceCell=original[65256:65264].hex(),rc=q.returncode,stdout=q.stdout.hex(),stderr=q.stderr.decode(),bytes=len(b),sha=h(b))
 if q.returncode:
  v['preserved']=b==b'sentinel' and t.st_mode==dest.stat().st_mode and t.st_mtime_ns==dest.stat().st_mtime_ns
  assert v['preserved']
 else:
  v['guest']=parent['guest'](dest);v['literalOriginalCell']=b[65256:65264].hex()
  for flag in ['--print-rpath','--print-needed']:
   x=sp.run([editor,flag,dest],capture_output=True);v[flag]=[x.returncode,x.stdout.hex(),x.stderr.hex()]
 def exported_bytes(file):
  script="import ctypes as c,sys;h=c.CDLL(sys.argv[1]);n=int(sys.argv[2]);b=(c.c_ubyte*n).in_dll(h,'watch');print(bytes(b).hex())"
  return sp.check_output([sys.executable,'-IS','-c',script,file,'2' if key.endswith('0-2') or key=='bothbytes' else '1'],text=True).strip()
 v['sourceWatch']=exported_bytes(src)
 if not q.returncode:v['finalWatch']=exported_bytes(dest)
 assert src.read_bytes()==original;z[key]=v
put('watch-'+label+'.json.gz',z)
