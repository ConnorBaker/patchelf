import hashlib,json,os,subprocess,sys,tempfile
from pathlib import Path
d=Path(sys.argv[1]); p=d/'split'; sources=json.loads((p/'candidate-results.json').read_bytes());h=lambda b:hashlib.sha256(b).hexdigest();exe=d/'product/lean/.lake/build/bin/patchelf';observed={}
for n,reference in sources.items():
 src=p/n; flags=['--force-rpath'] if n.startswith('15-') else []
 req='@'+str(p/'tail-request') if n.endswith('tail-src') else '$ORIGIN/libs'
 new=[]
 for inplace in [True,False]:
  with tempfile.TemporaryDirectory() as temp:
   path=Path(temp)/'in';out=path if inplace else path.with_name('out')
   path.write_bytes(src.read_bytes());path.chmod(0o751)
   r=subprocess.run([exe,*flags,'--set-rpath',req,*([] if inplace else ['--output',out]),path],capture_output=True)
   v=dict(exit=r.returncode,originalRetained=path.read_bytes()==src.read_bytes(),outputExists=out.exists(),outputMode=oct(out.stat().st_mode&511) if out.exists() else None,outputSHA=h(out.read_bytes()) if out.exists() else None)
   assert r.returncode==reference['proposed']['rc'],(n,v)
   if r.returncode:assert v['originalRetained'] and out.exists()==inplace
   else:assert v['outputSHA']==reference['proposed']['sha'] and (inplace or v['originalRetained'])
   new.append(v)
 observed[n]=new
(d/'publication.json').write_text(json.dumps(observed,indent=2)+'\n')
