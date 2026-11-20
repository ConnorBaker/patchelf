import hashlib,json,pathlib,subprocess,tempfile
from collections import Counter
W=pathlib.Path(__file__).resolve().parent
def call(*args):
 p=subprocess.run([W/'frozen',*args],capture_output=True)
 return [p.returncode,p.stdout.decode(),p.stderr.decode()]
def sha(b):return hashlib.sha256(b).hexdigest()
rows=[]
with tempfile.TemporaryDirectory(dir=W) as td:
 for source in sorted((W/'print-controls').glob('*.so')):
  if source.name.startswith('result') or source.stem.endswith('--1'):continue
  for mode in ['default','force'] if 'whole' in source.stem else ['default']:
   f=['--force-rpath']if mode=='force' else []
   a,b=(pathlib.Path(td)/n for n in ['set','mixed'])
   r=call(*f,'--set-rpath','/x','--output',a,source);m=call(*f,'--set-rpath','/x','--print-rpath','--output',b,source)
   assert r[0]==m[0]==0 and m[1]=='/old\n'
   left=a.read_bytes();right=b.read_bytes();pr=call('--print-rpath',b);assert pr[:2]==[0,'/x\n']
   diff=[(i,l,r) for i,(l,r) in enumerate(zip(left,right)) if l!=r];rows.append(dict(source=source.name,input=sha(source.read_bytes()),mode=mode,oldPrint=m,newPrint=pr,setSHA=sha(left),mixedSHA=sha(right),lengths=[len(left),len(right)],diff=diff))
(W/'reopen.json').write_text(json.dumps(rows,indent=2)+'\n');print(len(rows),[(r['source'],len(r['diff']),r['diff'][:8]) for r in rows if r['diff']])
