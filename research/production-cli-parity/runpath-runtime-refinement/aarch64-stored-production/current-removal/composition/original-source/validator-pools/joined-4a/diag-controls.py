import hashlib,json,subprocess,sys,struct
from pathlib import Path
def main(src,cli,outdir):
 src=src.read_bytes();outdir.mkdir(exist_ok=False)
 po,so=struct.unpack_from('<QQ',src,32);pc,sz,n=struct.unpack_from('<HHH',src,56)
 P=[struct.unpack_from('<IIQQQQQQ',src,po+56*i) for i in range(pc)]
 S=[struct.unpack_from('<IIQQQQIIQQ',src,so+64*i) for i in range(n)]
 ip=next(i for i,p in enumerate(P) if p[0]==2)
 isec=next(i for i,s in enumerate(S) if s[1]==6)
 start=P[ip][2];stop=next(i+16 for i in range(0,P[ip][5],16) if struct.unpack_from('<Q',src,start+i)[0]==0)
 rows={}
 for name,cut,wrong in [('valid',0,False),('partial',-1,False),('owner',0,True),('both',-1,True),('partial-padding',1,False)]:
  b=bytearray(src);struct.pack_into('<QQ',b,po+56*ip+32,stop+cut,stop+cut)
  if wrong:struct.pack_into('<I',b,so+64*isec+40,0)
  f=outdir/(name+'.elf');f.write_bytes(b);o=outdir/(name+'.out');o.write_bytes(b'sentinel')
  res=subprocess.run([cli,'--set-rpath','/x','--output',o,f],capture_output=True,timeout=60)
  rows[name]={'src':hashlib.sha256(b).hexdigest(),'rc':res.returncode,'error':res.stderr.decode(),'untouched':o.read_bytes()==b'sentinel'}
  assert f.read_bytes()==b
 print(json.dumps(rows,indent=2))
if __name__=='__main__':main(Path(sys.argv[1]),sys.argv[2],Path(sys.argv[3]))
