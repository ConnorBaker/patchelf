import argparse,subprocess,tempfile,os,hashlib,struct,json
from pathlib import Path
P=argparse.ArgumentParser()
for n in ['sdk','lib','source','log']:P.add_argument('--'+n,required=True,type=Path)
P.add_argument('--only',default='')
a=P.parse_args();sdk,lib,source,log=(getattr(a,n).resolve() for n in ['sdk','lib','source','log'])
src=source.read_bytes();sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(src)=='abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70'
env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=str(lib))
here=Path(__file__).resolve().parent
def run(file,args):
 cmd=[sdk/'lean','--run',file,*args]; local=env.copy()
 if file.name=='ReadMain.lean':
  cmd=[sdk/'lean',file];local['I386_MAIN_ARGS']='\n'.join(map(str,args))
 if file.name=='PublicCase.lean':
  cmd=[sdk/'lean',file];local['I386_PUBLIC_CASE']='\n'.join(map(str,args))
 p=subprocess.run(cmd,cwd=lib,env=local,capture_output=True,text=True)
 if file.name=='ReadMain.lean':
  assert p.returncode==0,(p.stdout,p.stderr)
  lines=p.stdout.splitlines()
  marker=[s for s in lines if s.startswith('I386_MAIN_EXIT=')]
  assert len(marker)==1,(p.stdout,p.stderr)
  return int(marker[0].split('=')[1]),'\n'.join(s for s in lines if s!=marker[0]),p.stderr.strip()
 return p.returncode,p.stdout.strip(),p.stderr.strip()
records=[]
with tempfile.TemporaryDirectory() as tmp:
 d=Path(tmp)
 for name in ['upstream','relative-overlap','relative-adjacent','tls-overlap','tls-adjacent','os-overlap','os-adjacent','relent','double-overlap']:
  if a.only and name!=a.only: continue
  b=bytearray(src);off=1348+11*8+(4 if name.endswith('overlap') else 0)
  if name.startswith(('relative','double')):struct.pack_into('<II',b,0x298,0x8049000+off,8)
  if name.startswith(('tls','os','double')):struct.pack_into('<IIIIIIII',b,52+7*32,7 if name.startswith(('tls','double')) else 0x60000042,off,0x8049000+off,0x8049000+off,4,4,4,4)
  if name=='relent':struct.pack_into('<I',b,1348+20*8+4,9)
  f=d/name;f.write_bytes(b)
  for force in [False,True]:
   mode='force' if force else 'default'
   for abi in (['Linux','SYSV'] if name=='upstream' else ['Linux']):
    args=(['--force-rpath'] if force else [])+['--set-os-abi',abi,'--set-rpath','$ORIGIN/libs'];dest=d/'dest';dest.write_bytes(b'sentinel')
    rc,stdout,stderr=run(here/'ReadMain.lean',args+['--output',dest,f])
    assert rc==(1 if name.endswith('overlap') or name=='relent' else 0),(name,rc,stderr)
    if rc: assert dest.read_bytes()==b'sentinel'
    alt=d/'predicted';alt.write_bytes(b'sentinel')
    qual=run(here/'PublicCase.lean',[f,alt,abi,mode]);assert qual[0]==0,qual
    if qual[1]=='ok':assert rc==0 and alt.read_bytes()==dest.read_bytes()
    if name=='upstream':assert qual[1]=='ok'
    branch=run(here/'Choice.lean',[f,mode]);assert branch[0]==0,branch
    records.append(dict(name=name,force=force,abi=abi,source=sha(b),rc=rc,stdout=stdout,stderr=stderr,result=sha(dest.read_bytes()),size=dest.stat().st_size,qualified=qual[1],direct=branch[1]))
    print(name,mode,abi,rc,qual[1],branch[1],flush=True)
log.write_text(json.dumps(records,indent=2)+'\n')
