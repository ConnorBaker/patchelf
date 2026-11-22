import sys,struct,tempfile,json,gzip,hashlib,subprocess
from pathlib import Path
sys.path.insert(0,sys.argv[1])
from replay import ROOT,SOURCE,rows,layout
d=Path.cwd();k=sys.argv[2];exe=d/(k+'-run')
original=gzip.decompress(SOURCE.read_bytes());pos,size,pool=layout(original)
dyn=list(struct.iter_unpack('<QQ',original[pos:pos+size]));null=next(i for i,r in enumerate(dyn) if not r[0]);addr=next(v for t,v in dyn if t==29);assert null+1<len(dyn)
sh=struct.unpack_from('<Q',original,40)[0];sw,n=struct.unpack_from('<HH',original,58)
secs=[struct.unpack_from('<IIQQQQIIQQ',original,sh+i*sw) for i in range(n)]
sym=next(s for s in secs if s[1]==11);need=next(s for s in secs if s[1]==0x6ffffffe)
out={}
with tempfile.TemporaryDirectory() as t:
 w=Path(t)
 for lbl,ofs,fmt,words in [
  ('physical-after-null',pos+(null+1)*16,'<QQ',(1,addr+1)),('symbol-suffix',sym[4]+24,'<I',(addr+1,)),
  ('version-suffix',need[4]+4,'<I',(addr+1,)),('invalid-active-index',next(x[3] for x in rows(original) if x[0]==29)+8,'<Q',(len(pool)+1,)),
  ('empty-interior-nul',next(x[3] for x in rows(original) if x[0]==14)+8,'<Q',(addr+len('/selected-long'),)),
  ('empty-independent-nul',next(x[3] for x in rows(original) if x[0]==14)+8,'<Q',(0,))]:
  b=bytearray(original);struct.pack_into(fmt,b,ofs,*words);f=w/'input';f.write_bytes(b)
  for op in [['--set-rpath','/s'],['--set-rpath','/'+'b'*80]]:
   dest=w/'out';dest.write_bytes(b'SENT');p=subprocess.run([exe,*op,'--output',dest,f],capture_output=True)
   assert f.read_bytes()==b
   if p.returncode:assert dest.read_bytes()==b'SENT'
   out[lbl+op[-1][:3]]=[p.returncode,p.stderr.decode().replace(t,'$TMP'),hashlib.sha256(dest.read_bytes()).hexdigest(),[] if p.returncode else rows(dest.read_bytes())]
(d/(k+'.hazards.json')).write_text(json.dumps(out,indent=2))
