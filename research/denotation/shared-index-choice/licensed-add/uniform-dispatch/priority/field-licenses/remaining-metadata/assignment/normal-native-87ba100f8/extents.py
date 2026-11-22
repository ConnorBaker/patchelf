from paired import *
import struct,runpy
w=d/'bounds';w.mkdir()
rdr=r/'research/denotation/shared-index-choice/licensed-add/uniform-dispatch/priority/field-licenses/remaining-metadata'
m=runpy.run_path(str(rdr/'replay.py')); list(m['g']['sources'](w))
b=(d/'original').read_bytes();note=struct.pack('<III',4,4,1)+b'XYZ\0'+bytes.fromhex('78563412')
res={}
def trial(name,src,comp):
 f=w/name;f.write_bytes(src);out={'source':h(src),'editors':{}};res[name]=out
 for lab,edr in [('6ea',selected),('candidate',ed),('debug',ed),('upstream',kit.REFERENCE)]:
  dst=w/(name+'-'+lab);dst.write_bytes(b'sentinel');dst.chmod(0o640);pre=dst.stat()
  validate=lambda file: sp.run([edr,'validate',file],text=True,capture_output=True) if lab!='upstream' else None
  v=validate(f);args=['--debug'] if lab=='debug' else []
  q=sp.run([edr,*args,'--add-rpath',comp,'--output',dst,f],text=True,capture_output=True)
  row={'rc':q.returncode,'sha':suite.digest(dst),'stderr':q.stderr.replace(str(w),'$WORK'),'stdout':q.stdout,'validate':None if v is None else [v.returncode,v.stderr]};out['editors'][lab]=row
  if q.returncode:row['preserved']=dst.read_bytes()==b'sentinel' and dst.stat().st_mode==pre.st_mode and dst.stat().st_mtime_ns==pre.st_mtime_ns;assert row['preserved']
  else:
   v=validate(dst);row['finalValidate']=None if v is None else [v.returncode,v.stderr]
   if name.endswith('note'):
    data=dst.read_bytes();row['declared']=struct.unpack_from('<IIQQQQQQ',data,64+56*3);row['originalNoteBytesRecovered']=data[len(b):len(b)+20].hex()
  assert f.read_bytes()==src
 put('extents.json.gz',res)
for name,typ,off,n,raw in [('backed-note',4,len(b),20,b+note),('truncated-note',4,len(b),21,b+note),('empty-note',4,len(b)+1,0,b),('unused',0,len(b)+1,99999,b)]:
 data=bytearray(raw);s=64+56*3;struct.pack_into('<I',data,s,typ);struct.pack_into('<QQQQQ',data,s+8,off,0,0,n,n);trial(name,data,'x')
prior=w/'prior';sp.run([selected,'--add-rpath','x','--output',prior,d/'original'],check=True)
assert suite.digest(prior).startswith('aaa68d50')
for n in [32,288,544,3072,3073,4128]:
 data=m['move'](prior.read_bytes(),208);struct.pack_into('<QQ',data,208,n,n);trial(str(n),data,'y')
