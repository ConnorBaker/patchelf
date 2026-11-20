from pathlib import Path
import hashlib,json,os,subprocess
import argparse
p=argparse.ArgumentParser()
for arg in ['stage','cases','exe','lean','out','prior']:p.add_argument('--'+arg,type=Path,required=True)
a=p.parse_args()
k=str(a.stage.resolve());srcRoot=a.cases.resolve();exe=a.exe.resolve();lean=a.lean.resolve();d=a.out.resolve()
d.mkdir(parents=True,exist_ok=True)
prior=json.loads(a.prior.read_text())
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
env=dict(os.environ,LEAN_PATH=k+'/olean')
def run(args):
 r=subprocess.run(args,cwd=k+'/src',env=env,capture_output=True)
 return dict(args=list(map(str,args)),status=r.returncode,stdout_hex=r.stdout.hex(),stderr_hex=r.stderr.hex())
receipt={'binary_sha256':sha(exe),'cases':{}}
for label,info in sorted(json.loads((srcRoot/'inputs.json').read_text()).items()):
 if not label.startswith('decoy1541'):continue
 src=srcRoot/label/'source'
 c=d/label;c.mkdir()
 mid=c/'set';out=c/'removed'
 inp=sha(src); assert inp==info['sha']
 text=info['request']
 w=run([lean,'-j1','-DwarningAsError=true','-DmaxHeartbeats=200000','--run','PrintedWitness.lean',src,text])
 log=receipt['cases'][label]={'input_sha256':inp,'request':text,'witness':w}
 if '-dynamic512-' in label:
  assert w['status']==1
  assert sha(src)==inp
  continue
 assert w['status']==0
 for n,args,expected in [('initial',['--print-rpath',src],b'\n'),('set',['--set-rpath',text,'--output',mid,src],b''),('reopen',['--print-rpath',mid],text.encode()+b'\n'),('remove',['--remove-rpath','--output',out,mid],b''),('reopen_removed',['--print-rpath',out],b'\n')]:
  r=log[n]=run([exe,*args])
  assert r['status']==0 and bytes.fromhex(r['stdout_hex'])==expected,(label,n,r)
 log.update(middle_sha256=sha(mid),removed_sha256=sha(out),source_after=sha(src))
 assert inp==sha(src)
for label,case in receipt['cases'].items():
 for field,val in case.items():
  old=prior['cases'][label][field]
  if isinstance(val,dict):
   assert [val[x] for x in ('status','stdout_hex','stderr_hex')]==[old[x] for x in ('status','stdout_hex','stderr_hex')], (label,field,val,old)
  else: assert val==old,(label,field,val,old)
(d/'evidence.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(d)
