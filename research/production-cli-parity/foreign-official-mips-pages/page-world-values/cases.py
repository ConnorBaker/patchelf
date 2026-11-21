from pathlib import Path
import os,sys,subprocess as sp,struct,hashlib,json
w=Path(sys.argv[1]).resolve();sdk=Path(sys.argv[2]).resolve();f=Path(sys.argv[3]).resolve();g=Path(sys.argv[4]).resolve()
a=bytearray(f.read_bytes());ph=struct.unpack_from('<I',a,28)[0];sz,n=struct.unpack_from('<HH',a,42);ds=[i for i in range(n) if struct.unpack_from('<I',a,ph+i*sz)[0]==2];assert len(ds)==1;struct.pack_into('<I',a,ph+ds[0]*sz,0)
x=w/'no-pt-dynamic';x.write_bytes(a);out={};captures={}
for tag in ('original','candidate'):
 stage=w/tag;cwd=stage/'comparison';env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=str(cwd)+':'+str(stage/'lib'));res=[]
 for file in (f,g,x):
  dest=cwd/'case-output';dest.unlink(missing_ok=True)
  txt=sp.check_output([sdk/'lean','--run',w/'Cases.lean',file],env=env,cwd=cwd,text=True)
  if dest.exists():
   if tag=='original': captures[file.name]=dest.read_bytes()
   else: assert captures[file.name]==dest.read_bytes()
  H=lambda b:hashlib.sha256(b).hexdigest()
  res.append(dict(src=H(file.read_bytes()),lines=txt.splitlines(),out=H(dest.read_bytes()) if dest.exists() else None))
 out[tag]=res
assert out['original']==out['candidate'];assert out['original'][2]['lines'][0].startswith('ok ') and out['original'][2]['lines'][2].startswith('error ')
(w/'cases.json').write_text(json.dumps(out,indent=2)+'\n'); print(out['candidate'][2])
