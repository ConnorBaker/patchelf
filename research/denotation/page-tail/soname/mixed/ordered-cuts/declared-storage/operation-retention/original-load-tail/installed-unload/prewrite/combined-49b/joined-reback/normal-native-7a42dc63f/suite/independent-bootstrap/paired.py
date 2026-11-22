import pathlib,struct,subprocess,json,hashlib,shutil,sys,os
import argparse
p=argparse.ArgumentParser()
p.add_argument('native',type=pathlib.Path);p.add_argument('upstream',type=pathlib.Path);p.add_argument('fixtures',type=pathlib.Path);p.add_argument('scratch',type=pathlib.Path)
a=p.parse_args()
D=a.scratch.resolve();D.mkdir(exist_ok=False)
C=a.fixtures.resolve()
assert hashlib.sha256(a.native.read_bytes()).hexdigest()=='b1b24e89d20fc2a3c58fb9c2e5e7c324007b43d9907cfbe90e30b7716a21fcc1'
rtld=D/'rtld'
b=bytearray((C/'guest').read_bytes())
ph=struct.unpack_from('<Q',b,32)[0];size,n=struct.unpack_from('<HH',b,54)
for i in range(n):
 p=ph+i*size
 if struct.unpack_from('<I',b,p)[0]==3:
  off=struct.unpack_from('<Q',b,p+8)[0];ln=struct.unpack_from('<Q',b,p+32)[0]
  val=str(rtld).encode()+b'\0';assert len(val)<=ln;b[off:off+ln]=val.ljust(ln,b'\0')
guest=D/'paired-guest';guest.write_bytes(b);guest.chmod(0o755)
ref=a.upstream.resolve()
assert hashlib.sha256(ref.read_bytes()).hexdigest()=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
env={k:v for k,v in os.environ.items() if not k.startswith('LD_')}
originals={p:hashlib.sha256(p.read_bytes()).hexdigest() for p in C.iterdir() if p.is_file()}
pins=json.loads(pathlib.Path(__file__).with_name('copied-inputs.json').read_text())
for name,record in pins.items():
 assert originals.get(C/name)==record['sha256'],name
a0=(C/'policy0').read_bytes();a1=(C/'policy1').read_bytes()
assert len(a0)==len(a1) and sum(x!=y for x,y in zip(a0,a1))==1
rows=[]
def run(a):
 r=subprocess.run([str(x) for x in a],capture_output=True,env=env);return dict(argv=[str(x) for x in a],status=r.returncode,stdout=r.stdout.decode(errors='replace'),stderr=r.stderr.decode(errors='replace'))
for name in ['original','policy0','policy1']:
 src=C/name
 for editor,tool in [('source',None),('candidate',a.native.resolve()),('upstream',ref)]:
  for force in ([False] if tool is None else [False,True]):
   out=D/(name+'-'+editor+('-force' if force else '-run'))
   edit=None
   if tool is None:shutil.copyfile(src,out)
   else:edit=run([tool,*(['--force-rpath'] if force else []),'--set-rpath','$ORIGIN/../lib','--output',out,src])
   if tool is not None: assert edit['status']==0,edit
   if out.exists():
    out.chmod(0o755);shutil.copyfile(out,rtld);rtld.chmod(0o755)
    boot=run([guest]);probe=run([sys.executable,'-c','import ctypes,sys; p=ctypes.CDLL(sys.argv[1]);print(p.probe())',out])
    assert boot['status']==(127 if name=='policy1' and tool is not None else 43),boot
    assert probe['status']==0 and probe['stdout']=='47\n',probe
    rows.append(dict(name=name,editor=editor,force=force,input_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),output_sha256=hashlib.sha256(out.read_bytes()).hexdigest(),edit=edit,boot=boot,probe=probe))
   else:rows.append(dict(name=name,editor=editor,force=force,edit=edit))
(D/'paired-results.json').write_text(json.dumps(rows,indent=2)+'\n')
for r in rows: print(r['name'],r['editor'],r['force'],r.get('edit',{}).get('status') if r.get('edit') else None,r.get('boot',{}).get('status'),r.get('probe',{}).get('stdout','').strip())

assert all(hashlib.sha256(p.read_bytes()).hexdigest()==h for p,h in originals.items())
