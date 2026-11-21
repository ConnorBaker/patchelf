from pathlib import Path
import os,struct,json,subprocess,hashlib
def get(b,p):return struct.unpack_from('<I',b,p)[0]
def put(b,p,x):struct.pack_into('<I',b,p,x)
def coordinates(b):
 ph,sh=struct.unpack_from('<II',b,28);ps,pn,ss,sn=struct.unpack_from('<4H',b,42)
 p,=[ph+i*ps for i in range(pn) if get(b,ph+i*ps)==2]
 s,=[sh+i*ss for i in range(sn) if get(b,sh+i*ss+4)==6]
 return p,s
def run(args):return subprocess.run(args,capture_output=True,text=True)
root=json.loads(Path('extent.json').read_bytes())['cases']
cases={str(x['sizes']):tuple(x['sizes']) for x in root}
cases.update({'long-program':(240,240,200),'long-section':(200,240,240),'separate-owner':(208,240,200),'unequal-active':(208,240,200),'no-stop':(192,240,200),'nonzero-spare':(200,240,200),'memory-too-small':(208,200,200),'new-ownership':(200,240,200),'new-mapped-owner':(200,240,200)})
expected=set(['separate-owner','unequal-active','no-stop','nonzero-spare','memory-too-small','new-ownership','new-mapped-owner'])
r={}
for key,(pf,pm,sf) in cases.items():
 b=bytearray(Path('src.elf').read_bytes());p,s=coordinates(b);origin=get(b,s+16);sh=get(b,32)
 for x,y in zip([p+16,p+20,s+20],[pf,pm,sf]):put(b,x,y)
 if key in ['long-section','long-program']:
  # Owned dormant bytes above the second NULL remain unchanged.
  b[origin+224:origin+232]=b'RESIDUAL'
 if key in ['separate-owner','unequal-active']:
  payload=bytearray(b[origin:origin+240])
  if key=='unequal-active':put(payload,8,0x12341234)
  off=(len(b)+3)&~3;b.extend(bytes(off-len(b))+payload);put(b,s+16,off)
 if key=='nonzero-spare':b[origin+204]=0x7a
 if key=='new-ownership':
  # Independent file-backed .comment watches the new zero cell.
  h=sh+27*40;put(b,h+16,origin+200);put(b,h+20,8)
 if key=='new-mapped-owner':
  # An additional rounded/split LOAD would change DYNAMIC's elected file origin.
  ph=get(b,28);i=7;c=ph+i*32
  for j,x in enumerate((1,0,get(b,p+8)-0x544,0,0x1000,0x1000,6,0x1000)):put(b,c+j*4,x)
 src=Path('source');src.write_bytes(b);src.chmod(0o755)
 room=run(['lean','--run','CheckRoom.lean','source'])
 row={'sizes':[pf,pm,sf],'room':[room.returncode,room.stdout.strip(),room.stderr.strip()]};r[key]=row
 for force in [False,True]:
  dst=Path('out');dst.write_bytes(b'sentinel');dst.chmod(0o755)
  ans=run(['lean','--run','MainTrial.lean','--set-os-abi','linux',*(['--force-rpath'] if force else []),'--set-rpath','$ORIGIN/libs','--output','out','source'])
  data=dst.read_bytes(); res={'exit':ans.returncode,'err':ans.stderr.strip(),'sha':hashlib.sha256(data).hexdigest()};row[str(force)]=res
  if not ans.returncode:
   pp,ss=coordinates(data);sz=[get(data,j) for j in [pp+16,pp+20,ss+20]];res['sizes']=sz
   start=get(data,ss+16)
   res['residual']=data[start+208:start+max(pf,sf)].hex()==b[origin+208:origin+max(pf,sf)].hex()
   ob=run(['lean','--run','Probe.lean','source','out','15' if force else '29']);res['observed']=ob.stdout.strip()
   qemu=os.environ['QEMU'];g=run([qemu,'-L',str(Path('guest').resolve()),str(dst.resolve())]);ls=run([qemu,str(Path('guest/lib/ld-linux.so.2').resolve()),'--list',str(dst.resolve())])
   res['guest']=[g.returncode,g.stdout.strip(),'/libs/libc.so.6' in ls.stdout]
   assert sz==[max(208,v) for v in [pf,pm,sf]] and res['residual'] and res['guest']==[0,'Hello world',True] and res['observed'].startswith('Except.ok'),(key,res)
  if key not in expected and ans.returncode:print('FAILED',key,res,flush=True)
 Path('matrix.json').write_text(json.dumps(r,sort_keys=True,indent=2)+'\n')
