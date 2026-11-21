import json,pathlib,sys,os,subprocess,hashlib
from matrix import Image,cases,goal
D=pathlib.Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def run(sdk,lib):
 outs=D/'out';outs.mkdir(exist_ok=True)
 prog=['import Patchelf.Main','#eval (do']
 lines=[]
 for p in sorted((D/'data').glob('*.2')):
  src=p.read_bytes();old=['libbar.so','libfoo.so','libc.so.6']
  for key,args in cases:
   dst=outs/(p.name+'-'+key);dst.write_bytes(b'SENTINEL');dst.chmod(0o640)
   prog.append('  let rc ← _root_.main '+json.dumps([*args,'--output',str(dst),str(p)])+'\n  IO.println ("status "++toString rc)')
   lines.append((p,key,dst,goal(args,old)))
 prog.append('  pure () : IO Unit)')
 drv=D/'Batch.lean';drv.write_text('\n'.join(prog)+'\n')
 res=subprocess.run([sdk,str(drv)],env={**os.environ,'LEAN_PATH':lib},capture_output=True,text=True)
 (D/'driver.log').write_text(res.stdout+res.stderr)
 assert res.returncode==0,res.stderr+res.stdout[:400]
 rc=[int(l.split()[-1]) for l in res.stdout.splitlines() if l.startswith('status ')]
 assert len(rc)==len(lines),(rc,res.stdout[:450])
 results=[]
 for (p,k,dst,want),c in zip(lines,rc):
  b=dst.read_bytes();s=p.read_bytes(); r=dict(case=k,input=p.name,rc=c,sha=sha(b),size=len(b),original_size=len(s),expected=want)
  if not c:
   src=Image(s);out=Image(b)
   va=int.from_bytes(src.mapped(0x08001492,4),'little')
   r.update(fixed=[x.decode() for x in out.names(va)],loaded=[x.decode() for x in out.names(next(p[2] for p in out.programs if p[0]==2))],diff=[i for i,(x,y) in enumerate(zip(s,b)) if x!=y])
  else: assert b==b'SENTINEL'
  results.append(r)
 (D/'results.json').write_text(json.dumps(results,indent=2)+'\n')
 print([(r['input'],r['case'],r['rc'],r.get('loaded')==r['expected'] and r.get('fixed')==r['expected']) for r in results])
if __name__=='__main__':run(*sys.argv[1:])
