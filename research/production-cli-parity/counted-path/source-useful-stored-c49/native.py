"""Reopen each normal output using the native loader and independently read the reported path."""
import argparse,ctypes,hashlib,json,lzma,os,subprocess,sys
from pathlib import Path
ap=argparse.ArgumentParser()
ap.add_argument('--editor',type=Path,required=True)
ap.add_argument('--work',type=Path,required=True)
args=ap.parse_args()
fixtures=Path(__file__).resolve().parent/'fixtures'; work=args.work.resolve();work.mkdir(parents=True,exist_ok=False)
editor=args.editor.resolve()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(cmd,**kwargs):return subprocess.run(cmd,capture_output=True,text=True,check=True,**kwargs).stdout.strip()
def observe(src):
 guest=run([work/'mapped',src],env=env)
 sym=run([sys.executable,'-c',"import ctypes,sys;f=ctypes.CDLL(sys.argv[1]);print(ctypes.c_ubyte.in_dll(f,'stub').value)",src],env=env)
 return dict(loaded=guest,stubFirstByte=int(sym))
env=dict(os.environ,LD_LIBRARY_PATH=str(work))
run(['cc','-O2',fixtures/'mapped.c','-ldl','-o',work/'mapped'])
(work/'dep.c').write_text('int dependency_marker;\n')
for dep in ['tail','other','diff']:run(['cc','-shared','-fPIC',work/'dep.c','-Wl,-soname,'+dep,'-o',work/dep])
results={'editor':sha(editor),'inputs':{}}
for case,arg in [('p1m0','operand-81.bin'),('competing-513','operand-513.bin'),('regular-object','operand-81.bin')]:
 src=work/(case+'.so');src.write_bytes(lzma.decompress((fixtures/(case+'.so.xz')).read_bytes()))
 record=dict(source=sha(src),guest=observe(src),request=sha(fixtures/arg),modes={})
 for force in [False,True]:
  dest=work/(case+('-forced' if force else '-run')+'.so')
  cmd=[editor,*(['--force-rpath'] if force else []),'--set-rpath','@'+str(fixtures/arg),'--output',dest,src];run(cmd)
  prefix=(fixtures/arg).read_bytes().split(b'\0',1)[0].decode()
  seen=observe(dest)
  assert seen==dict(loaded=('15 ' if force else '29 ')+prefix,stubFirstByte=record['guest']['stubFirstByte']),(case,seen)
  assert run([editor,'--print-rpath',dest])==prefix
  a,b=src.read_bytes(),dest.read_bytes()
  record['modes']['force' if force else 'run']=dict(sha256=sha(dest),size=len(b),changed=sum(x!=y for x,y in zip(a,b))+abs(len(a)-len(b)),guest=seen)
 assert sha(src)==record['source'];results['inputs'][case]=record
print(json.dumps(results,indent=2))
