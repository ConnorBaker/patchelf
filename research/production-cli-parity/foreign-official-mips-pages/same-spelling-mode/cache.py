"""Build the MIPS fixture's actual resolution cache with upstream, then retag it."""
from pathlib import Path
import subprocess,sys,json,hashlib,tempfile
cpp,editor,original=sys.argv[1:4]
def run(*a):
 p=subprocess.run(a,capture_output=True);return p.returncode,p.stderr.decode()
def H(p):return hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory() as tmp:
 t=Path(tmp); path='$ORIGIN/libs';elf=t/'path';cache=t/'cached';result={}
 for key,cmd,out in [('path',[cpp,'--force-rpath','--set-rpath',path,'--output',elf,original],elf),('cache',[cpp,'--build-resolution-cache','--output',cache,elf],cache)]:
  rc,msg=run(*cmd);assert rc==0 and out.exists(),(cmd,rc,msg);result[key]=[H(out),msg]
 notes=subprocess.check_output(['readelf','-nW',cache],text=True)
 assert 'NixOS' in notes,result
 result['note']=next(l.strip() for l in notes.splitlines() if 'NixOS' in l)
 for key,tool in [('cpp',cpp),('candidate',editor)]:
  for mode,opts in [('same',['--force-rpath']),('change',[])]:
   dest=t/(key+mode);dest.write_bytes(b'sentinel')
   rc,msg=run(tool,*opts,'--set-rpath',path,'--output',dest,cache)
   result[key+mode]=[rc,msg,H(dest),dest.read_bytes()==cache.read_bytes(),dest.read_bytes()==b'sentinel']
 print(json.dumps(result,indent=2))
