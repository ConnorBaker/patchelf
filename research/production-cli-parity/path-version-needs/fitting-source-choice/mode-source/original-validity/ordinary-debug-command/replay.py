from pathlib import Path
import argparse,gzip,subprocess,struct,sys,os
p=argparse.ArgumentParser();here=Path(__file__).resolve().parent
for k in ('old','new','upstream','scanner','work'):p.add_argument('--'+k,type=Path,required=True)
p.add_argument('--source-packet',type=Path,default=here.parent/'independent-link-command')
a=p.parse_args();w=a.work.resolve();w.mkdir()
for name,target in [('source','canonical.so'),('alternate','alternate/libhiapi.so'),('providers','providers/libhiapi.so')]:
 f=w/target;f.parent.mkdir(exist_ok=True);f.write_bytes(gzip.decompress((a.source_packet/(name+'.so.gz')).read_bytes()))
(w/'tag.so').write_bytes(gzip.decompress((here/'tag-object.so.gz').read_bytes()))
src=(w/'canonical.so').read_bytes();h=struct.unpack_from('<Q',src,40)[0]
for link,f in [(7,'self.so'),(20,'matched.so')]:
 b=bytearray(src);struct.pack_into('<I',b,h+7*64+40,link)
 if link==20:
  struct.pack_into('<H',b,60,21);struct.pack_into('<IIQQQQIIQQ',b,h+20*64,0,3,0,0,150000,156,0,0,1,0);b[150000:150069]=b[2560:2629]
 (w/f).write_bytes(b)
for release,editor in [('original3b',a.old),('fixed',a.new),('upstream',a.upstream)]:
 for tag in (False,True):
  out=w/(release+('-tag' if tag else ''))
  cmd=[sys.executable,here/'controls.py','--editor',editor.resolve(),'--out',out,'--source',w/'canonical.so','--matched',w/'matched.so','--self',w/'self.so','--providers',w/'providers','--alternate',w/'alternate','--scanner',a.scanner.resolve()]
  if tag:cmd+=['--object-only',w/'tag.so']
  subprocess.run(cmd,check=True)
subprocess.run([sys.executable,here/'compare.py',w,here],check=True)
