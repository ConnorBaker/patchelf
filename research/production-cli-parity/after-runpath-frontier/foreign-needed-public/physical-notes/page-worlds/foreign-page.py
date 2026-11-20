"""Challenge the registered page observation on a PPC64 big-endian requester with real dependency/version data."""
from pathlib import Path
import argparse,hashlib,json,os,subprocess,struct,tempfile
p=argparse.ArgumentParser()
for arg in ('hidden','canonical','candidate','previous','lean','imports','runner','qemu','loader','provider','output'):
    p.add_argument('--'+arg,required=True,type=Path if arg!='imports' else str)
p.add_argument("--segment-stop",action="store_true",help="also exercise malformed NOTE segment termination")
a=p.parse_args()
digest=lambda b:hashlib.sha256(b).hexdigest()
result={}
with tempfile.TemporaryDirectory(prefix='foreign-source-review-') as tmp:
 d=Path(tmp);world=d/'providers';world.mkdir();(world/'test.so').write_bytes(a.provider.read_bytes())
 data=a.hidden.read_bytes()
 assert data[4:6]==bytes([2,2])
 ph=struct.unpack_from('>Q',data,32)[0];stride,count=struct.unpack_from('>HH',data,54)
 rows=[list(struct.unpack_from('>II6Q',data,ph+i*stride)) for i in range(count)]
 assert rows[3][0]==0x6474e550 and rows[7][0]==1 and rows[8][0]==4 and rows[7][2]==0x20000
 first,second,address=0x16000,0x26000,0x26000
 def fixture(alias,delta,fileSize,memSize):
  b=bytearray(data);ps=[p[:] for p in rows];n=ps[8][6]
  assert not any(b[first:first+n]) and not any(b[second:second+n])
  b[second:second+n]=b[0x20000:0x20000+n]
  for header in ps[7:9]:header[2:5]=[first,address,address]
  extra=[1,4,(second if alias else first)+delta,address+delta,address+delta,fileSize,memSize,0x10000]
  ps=ps[:3]+ps[4:9]+[extra]+ps[9:]
  for i,header in enumerate(ps):struct.pack_into('>II6Q',b,ph+i*stride,*header)
  return bytes(b)
 cases=[('canonical',a.canonical.read_bytes(),False),('hidden',data,False)]
 if a.segment_stop:
  from runpy import run_path
  malformed=run_path(str(Path(__file__).resolve().parents[1]/'segment-stop/malformed.py'))['malformed']
  cases=[(when+'-'+field,malformed(data,when,field),when=='only')
         for when in ('only','before','after') for field in ('name','descriptor')]
 for label,b,success in cases+[
     ('same-affine',fixture(False,256,1,1),True),('different-origin',fixture(True,256,1,1),False),
     ('worlds-disagree',fixture(True,4096,1,1),False),('zero-length',fixture(False,256,0,0),True),
     ('pure-bss-one-byte',fixture(False,256,0,1),False)]:
  sub=d/label;sub.mkdir();src=sub/'input.elf';src.write_bytes(b)
  old,new=b'libtest.so',b'test.so'; (sub/'old').write_bytes(old);(sub/'new').write_bytes(new)
  row={'source':digest(b)}
  for name,exe in [('previous',a.previous),('candidate',a.candidate)]:
   out=sub/name; out.write_bytes(b'sentinel')
   r=subprocess.run([exe,'--replace-needed',old,new,'--output',out,src],capture_output=True)
   row[name]={'exit':r.returncode,'stderr':r.stderr.decode().strip(),'output':digest(out.read_bytes())}
   if name=='candidate':
    assert (r.returncode==0)==success,(label,row)
    if not success: assert out.read_bytes()==b'sentinel'
  env=dict(os.environ,LEAN_PATH=a.imports,NEEDED_INPUT=str(src),NEEDED_OLD=str(sub/'old'),NEEDED_NEW=str(sub/'new'),NEEDED_OUTPUT=str(sub/'witness'))
  r=subprocess.run([a.lean,'-DwarningAsError=true',a.runner],cwd=a.runner.parent,env=env,capture_output=True)
  assert (r.returncode==0)==success,(label,r.stdout,r.stderr);row['witness_exit']=r.returncode
  if success:
   assert (sub/'witness').read_bytes()==(sub/'candidate').read_bytes()
   z=subprocess.run([a.qemu,a.loader,"--list",'--library-path',world,sub/'candidate'],capture_output=True,timeout=8)
   assert z.returncode==0 and os.fsencode(world/'test.so') in z.stdout,(label,z.stdout,z.stderr)
   row['musl_guest']={'exit':z.returncode,'selected_provider':'test.so','mode':'list'}
  else:
   assert not (sub/'witness').exists()
   reason=row['candidate']['stderr'].removeprefix('patchelf: ')
   assert reason.encode() in r.stdout+r.stderr,(label,reason,r.stdout,r.stderr)
   row['witness_diagnostic']=reason
  assert src.read_bytes()==b
  result[label]=row
a.output.write_text(json.dumps({'candidate':digest(a.candidate.read_bytes()),'previous':digest(a.previous.read_bytes()),'cases':result},indent=2)+'\n')
