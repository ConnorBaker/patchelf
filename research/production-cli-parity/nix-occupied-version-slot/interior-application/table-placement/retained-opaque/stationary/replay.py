from pathlib import Path
import argparse,gzip,json,os,subprocess
from observe import sha,elf,obs,call
p=argparse.ArgumentParser();p.add_argument('--lean-root',type=Path,required=True);p.add_argument('--sdk',type=Path,required=True);p.add_argument('--workdir',type=Path,required=True);a=p.parse_args()
D=Path(__file__).resolve().parent;W=a.workdir.resolve();W.mkdir(parents=True,exist_ok=True);(W/'case61').mkdir(exist_ok=True);L=a.lean_root.resolve();S=a.sdk.resolve();blob=gzip.decompress((D/'fixtures.bin.gz').read_bytes())
for f in json.loads((D/'fixtures.json').read_text()):
 b=blob[f['offset']:f['offset']+f['size']];assert len(b)==f['size']and sha(b)==f['sha256'];(W/'case61'/f['name']).write_bytes(b)
env=dict(os.environ,LEAN_PATH=str(L/'.lake/build/lib/lean')+':'+str(L/'.lake/packages/Cli/.lake/build/lib/lean'));env.pop('PATCHELF_DEBUG',None)
T=W/'stationary';T.mkdir(exist_ok=True);rows=[]
def opaque(b):
 ps,_,_=elf(b);return [(list(p),b[p[2]:p[2]+p[5]].hex())for p in ps if p[0]==0x6fffffb0]
def guest(p):return call(['python3','-c','import ctypes,sys; assert ctypes.CDLL(sys.argv[1]).answer()==47',p])
for name in ['opaque','baseline']:
 src=W/'case61'/f'{name}.so'
 for mode in ['plain','debug','env','forced','compound','page4k','page64k','page128k']:
  out=T/f'{name}-{mode}.so';sent=b'unchanged destination\n';out.write_bytes(sent);out.chmod(0o640)
  prefix={'plain':[],'debug':['--debug'],'env':[],'forced':['--force-rpath'],'compound':['--print-rpath'],'page4k':['--page-size','4096'],'page64k':['--page-size','65536'],'page128k':['--page-size','131072']}[mode]
  args=prefix+['--set-rpath','/x','--output',str(out),str(src)];r=subprocess.run([S/'bin/lean','--run',D/'Run.lean',*args],env=env|({'PATCHELF_DEBUG':'1'}if mode=='env'else{}),capture_output=True)
  row=dict(source=name,mode=mode,args=args,exit=r.returncode,stderr=r.stderr.decode(),stdout=r.stdout.decode(),sentinel=out.read_bytes()==sent,sentinelMode=out.stat().st_mode&0o777)
  if r.returncode==0:
   a=src.read_bytes();b=out.read_bytes();row|=obs(src,out);row['phtExact']=elf(a)[0]==elf(b)[0] and a[32:40]==b[32:40];row['opaque']=opaque(a)==opaque(b);row['guest']=guest(out);sp=T/f'{name}-{mode}-strip.so';row['strip']=call(['strip','--strip-debug','-o',sp,out]);row['strippedGuest']=guest(sp);origsp=T/f'{name}-original-strip.so';call(['strip','--strip-debug','-o',origsp,src]);row['strippedOpaque']=opaque(sp.read_bytes())==opaque(origsp.read_bytes())
  rows.append(row);print(name,mode,row['exit'],row.get('phtExact'),row.get('opaque'),row.get('guest'),row.get('strippedOpaque'),flush=True)
(T/'results.json').write_text(json.dumps(rows,indent=2))

assert len(rows)==16
for x in rows:
 if x['mode']=='compound':assert x['exit']==1 and x['sentinel'] and x['sentinelMode']==0o640 and 'partial DYNAMIC record' in x['stderr']
 else:assert x['exit']==0 and x['phtExact']and x['opaque']and x['nonpathEqual']and x['guest']['exit']==0 and x['strippedGuest']['exit']==0 and x['strippedOpaque']

for x in rows:
 if x['exit']==0:
  tag=15 if x['mode']=='forced' else 29
  assert x['paths'] and all([(t,text)for t,text in role]==[(tag,b'/x'.hex())]for role in x['paths'])
