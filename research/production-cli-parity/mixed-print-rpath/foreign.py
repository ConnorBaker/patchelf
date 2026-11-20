from pathlib import Path
import subprocess,os,json,hashlib
import argparse
p=argparse.ArgumentParser();p.add_argument('--output',type=Path,required=True);p.add_argument('--foreign-root',type=Path,required=True);p.add_argument('--reference',type=Path,required=True);p.add_argument('--lean',type=Path,required=True);p.add_argument('--lean-root',type=Path,required=True);cfg=p.parse_args()
w=cfg.output.resolve();w.mkdir(parents=True,exist_ok=True);assert not any(w.iterdir());root=cfg.lean_root.resolve();env=os.environ.copy();env['LEAN_PATH']=str(root/'.lake/build/lib/lean')+':'+str(root/'.lake/packages/Cli/.lake/build/lib/lean');lean=str(cfg.lean.resolve());ref=str(cfg.reference.resolve());out=[]
runner=Path(__file__).resolve().with_name('Run.lean')
for name in ['arm','s390x']:
 src=w/(name+'-rpath.so');subprocess.run([os.fsencode(ref),b'--set-rpath',b'RAW\xff',b'--output',os.fsencode(src),os.fsencode(str(cfg.foreign_root/(name+'-prepared.so')))],check=True)
 b=src.read_bytes()
 for mode,args in [('plain',[]),('mixed',['--set-os-abi','linux']),('path',['--set-rpath','NEXT'])]:
  dst=w/(name+'-'+mode);a=subprocess.run([lean,'--run',str(runner),'--print-rpath',*args,'--output',str(dst),str(src)],env=env,capture_output=True,timeout=120)
  r={'case':name,'mode':mode,'rc':a.returncode,'stdout':a.stdout.hex(),'stderr':a.stderr.decode(errors='backslashreplace'),'input':hashlib.sha256(b).hexdigest(),'output':hashlib.sha256(dst.read_bytes()).hexdigest() if dst.exists() else None,'unchanged':src.read_bytes()==b}
  assert a.stdout==b'RAW\xff\n' and r['unchanged'],r
  if mode!='path':assert a.returncode==0,r
  elif a.returncode:assert not dst.exists(),r
  if mode=='mixed':assert dst.read_bytes()==b[:7]+bytes([3])+b[8:]
  out.append(r);print(name,mode,'PASS',flush=True)
(w/'foreign.json').write_text(json.dumps(out,indent=2)+'\n')
