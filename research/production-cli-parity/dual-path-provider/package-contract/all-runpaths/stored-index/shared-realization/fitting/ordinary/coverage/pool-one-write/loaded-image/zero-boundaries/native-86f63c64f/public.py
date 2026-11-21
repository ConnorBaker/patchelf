"""Actual normal large-BSS commands and isolated loading; no fixture compiler."""
from pathlib import Path
import hashlib,json,os,re,stat,subprocess,sys,time
HERE=Path(__file__).resolve().parent
S=Path(sys.argv[4]).resolve();old=Path(sys.argv[1]).resolve();new=Path(sys.argv[2]).resolve();cpp=Path(sys.argv[3]).resolve()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
N=1<<21
zero=hashlib.sha256(bytes(N)).hexdigest();nonzero=bytearray(N);nonzero[N//2:N//2+4]=b'\x7fELF';nonzero=hashlib.sha256(nonzero).hexdigest()
def guest(path,bits):
 p=subprocess.run([sys.executable,'-I','-S',str(HERE.parent.parent/'native-split-zero/replay.py'),'--guest',str(path.resolve())],capture_output=True,text=True,timeout=15)
 assert p.returncode==0,(path,p.returncode,p.stderr)
 r=json.loads(p.stdout);assert r['array_len']==N and r['array_sha256']==(nonzero if bits else zero)and r['getter_samples']==([0,0,127,0]if bits else[0,0,0,0]);return r
results={}
for name in ['linked','spare','split','file-prefix']:
 src=S/'inputs'/(name+'.so');before=sha(src);n=name=='file-prefix';entry={'sourceSHA':before,'sourceGuest':guest(src,n),'runs':{}}
 for variant in ['fresh','sentinel']:
  entry['runs'][variant]={}
  for who,tool in [('selected',old),('corrected',new),('upstream',cpp)]:
   dest=S/(name+'.'+variant+'.'+who+'.so');dest.unlink(missing_ok=True)
   if variant=='sentinel':dest.write_bytes(b'sentinel');dest.chmod(0o640)
   cmd=[str(tool),'--force-rpath','--set-rpath','$ORIGIN/lib','--output',str(dest),str(src)]
   t=time.monotonic();p=subprocess.run(cmd,capture_output=True,text=True,timeout=30);dt=time.monotonic()-t
   r={'exit':p.returncode,'seconds':dt,'stderr':p.stderr.replace(str(S),'<stage>'),'stdout':p.stdout,'exists':dest.exists()}
   if dest.exists():r.update(sha=sha(dest),size=dest.stat().st_size,mode=stat.S_IMODE(dest.stat().st_mode),sentinel=dest.read_bytes()==b'sentinel')
   if p.returncode==0:
    v=subprocess.run([new,'validate',dest],capture_output=True,text=True);assert v.returncode==0,(name,who,v.stderr)
    r['validate']=v.returncode;r['guest']=guest(dest,n)
    tags=subprocess.check_output(['readelf','-Wd',dest],text=True);r['paths']=re.findall(r'\((RPATH|RUNPATH)\).*?\[(.*?)\]',tags);assert r['paths']==[('RPATH','$ORIGIN/lib')]
   elif variant=='sentinel':assert dest.read_bytes()==b'sentinel'and stat.S_IMODE(dest.stat().st_mode)==0o640
   else:assert not dest.exists()
   entry['runs'][variant][who]=r
 assert sha(src)==before
 results[name]=entry
assert all(results[n]['runs']['fresh']['corrected']['exit']==0 for n in ['linked','spare','split'])
assert results['split']['runs']['fresh']['selected']['exit']!=0
assert results['file-prefix']['runs']['fresh']['corrected']['exit']!=0
for n in ['linked','spare']:
 for variant in ['fresh','sentinel']:
  a=results[n]['runs'][variant];assert a['selected']['sha']==a['corrected']['sha']
payload={'source':'86f63c64f','base':'b1fdcd302','patchSHA':sha(S/'zero-fill.patch'),'nativeSHA':sha(new),'selectedSHA':sha(old),'upstreamSHA':sha(cpp),'request':'--force-rpath --set-rpath $ORIGIN/lib','cases':results}
(S/'public.json').write_text(json.dumps(payload,indent=2)+'\n')
for n,e in results.items():print(n,{v:{k:(r['exit'],r.get('sha','')[:12],round(r['seconds'],4))for k,r in rs.items()}for v,rs in e['runs'].items()})
