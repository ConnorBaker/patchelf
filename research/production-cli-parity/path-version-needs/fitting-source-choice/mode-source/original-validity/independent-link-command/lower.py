"""Validate both f8 certified lower modes against independent scanner / native provider results."""
import os,subprocess,hashlib,json,struct,sys
from pathlib import Path
out=Path(sys.argv[1]);scan=sys.argv[2];alt=sys.argv[3]
def word(b,off):return struct.unpack_from('<Q',b,off)[0]
def run(xs,env=None):
 p=subprocess.run(xs,capture_output=True,text=True,env=env,timeout=90)
 return [p.returncode,p.stdout,p.stderr]
report={}
for k in ('matched','distinct','self','original'):
 src=(out/(k+'.so')).read_bytes()
 for m in ('rpath','runpath'):
  f=out/(k+'-lower-'+m+'.so')
  if not f.exists():
   report[k+'-'+m]={'declined':(out/(k+'-lower-'+m+'.log')).read_text().strip()};continue
  b=f.read_bytes(); diff=[i for i in range(max(len(b),len(src))) if b[i:i+1]!=src[i:i+1]];groups=[]
  for i in diff:
   if groups and groups[-1][1]==i:groups[-1][1]+=1
   else:groups.append([i,i+1])
  g=run([sys.executable,'-c','import ctypes,sys;d=ctypes.CDLL(sys.argv[1]);print(d.answer(),d.second_need())',str(f)],dict(os.environ,LD_LIBRARY_PATH=alt))
  s=run([scan,str(f),'sdfjjsa4m5m5pddbg7qqd7zymszfpnm3-libseccomp-2.6.1-lib'])
  assert g[:2]==[0,('35' if m=='rpath' else '71')+' 99\n'] and s[:2]==[0,'']
  report[k+'-'+m]={'sha256':hashlib.sha256(b).hexdigest(),'size':len(b),'changedHalfOpen':groups,'guest':g,'scanner':s}
(out/'lower.json').write_text(json.dumps(report,indent=2)+'\n')
