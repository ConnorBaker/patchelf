#!/usr/bin/env python3
from pathlib import Path
import argparse,os,json,subprocess,shutil,hashlib,struct
p=argparse.ArgumentParser();p.add_argument('--sdk',type=Path,required=True);p.add_argument('--imports',type=Path,required=True);p.add_argument('--native',type=Path,required=True);p.add_argument('--stage',type=Path,required=True);p.add_argument('--synchronize',action='store_true');a=p.parse_args();here=Path(__file__).resolve().parent.parent/'shared-modes';D=a.stage.resolve();E=a.native.resolve();S=a.sdk.resolve()/'bin';env=dict(os.environ,LEAN_PATH=str(a.imports.resolve()),PATH=str(S)+':'+os.environ['PATH']);env.pop('LD_LIBRARY_PATH',None)
assert hashlib.sha256(E.read_bytes()).hexdigest()=='0ee901070dc593fc4643fd123315b88bb20fd49199c515b0d7c405102bbf6c1b'
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def view(p):
 b=p.read_bytes();sho=struct.unpack_from('<Q',b,40)[0];st,n=struct.unpack_from('<HH',b,58);ss=[struct.unpack_from('<IIQQQQIIQQ',b,sho+j*st)for j in range(n)];dy=[s for s in ss if s[1]==6];assert len(dy)==1;d=dy[0];pool=ss[d[6]];data=b[pool[4]:pool[4]+pool[5]];rows=[]
 for q in range(d[4],d[4]+d[5]-15,16):
  tag,val=struct.unpack_from('<QQ',b,q)
  if not tag:break
  if tag in [15,29]:
   end=data.index(0,val);rows.append({'ordinal':(q-d[4])//16,'tag':tag,'text':data[val:end].decode()})
 return rows
rows=[]
for oldmode in ['forced','ordinary']:
 root=D/('cross-shared'if a.synchronize else'cross')/oldmode;root.mkdir(parents=True,exist_ok=True)
 shutil.copytree(D/('provider-'+oldmode)/'providers',root/'providers',dirs_exist_ok=True)
 shutil.copytree(D/('provider-'+oldmode)/'alternate',root/'alternate',dirs_exist_ok=True)
 original=root/'source.so'
 if a.synchronize:
  h=subprocess.run([S/'lean','--run',here/'diagnostics/CrossSource.lean',D/('provider-'+oldmode)/'source.so',original,'29'if oldmode=='forced'else'15'],env=env,text=True,capture_output=True);assert h.returncode==0,(h.stdout,h.stderr)
 else:shutil.copyfile(D/('provider-'+oldmode)/'source.so',original)
 cached=root/'cached.so';c=subprocess.run([E,'--build-resolution-cache','--output',cached,original],env=env,text=True,capture_output=True)
 variants=[('absent',original)]
 if c.returncode==0:variants.append(('present',cached))
 else:rows.append({'cacheBuild':oldmode,'exit':c.returncode,'stderr':c.stderr})
 for cache,src in variants:
  before=H(src);old=view(src);assert len(old)==1
  for mode in ['ordinary','forced']:
   for spelling,text in [('equal',old[0]['text']),('changed','$ORIGIN/alternate')]:
    out=root/f'{cache}-{mode}-{spelling}.so';proof=out.with_suffix('.proof.so');args=(['--force-rpath']if mode=='forced'else[])+['--set-rpath',text,'--output',str(out),str(src)]
    p=subprocess.run([S/'lean','--run',here/'diagnostics/RequestCase.lean',mode,text,proof,src],env=env,text=True,capture_output=True)
    n=subprocess.run([E,*args],env=env,text=True,capture_output=True)
    qualified=p.returncode==0 and '"qualified"'in p.stdout
    assert p.returncode==0,(p.stdout,p.stderr)
    if qualified:assert n.returncode==0 and proof.read_bytes()==out.read_bytes()
    if n.returncode==0:
     after=view(out);assert len(after)==1 and after[0]['text']==text and after[0]['tag']==(15 if mode=='forced'else 29),(oldmode,mode,spelling,after)
    assert H(src)==before
    rows.append({'sourceMode':oldmode,'sourceTag':old[0]['tag'],'requestedMode':mode,'cache':cache,'spelling':spelling,'text':text,'input':str(src),'inputSha':before,'sourcePaths':old,'qualifier':'qualified'if qualified else'declined','qualificationLog':p.stdout,'nativeExit':n.returncode,'nativeError':n.stderr,'output':str(out)if n.returncode==0 else None,'outputSha':H(out)if n.returncode==0 else None,'outputPaths':view(out)if n.returncode==0 else None})
(D/('cross-shared.json'if a.synchronize else'cross.json')).write_text(json.dumps({'binarySha':H(E),'cases':rows},indent=2));print([(x['cache'],x['sourceTag'],x['requestedMode'],x['spelling'],x['qualifier'],x['nativeExit'])for x in rows if 'sourceTag'in x])
