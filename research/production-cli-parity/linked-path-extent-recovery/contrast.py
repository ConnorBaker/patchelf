"""Run the public editor on both bound source packages and compare the actual native provider."""
import argparse,hashlib,json,os,re,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ['reference','editor','out']:p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();a.out.mkdir()
sha=lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
def run(cmd,**kw):
 q=subprocess.run(cmd,capture_output=True,text=True,timeout=60,**kw);return [q.returncode,q.stdout.strip(),q.stderr.strip()]
def provider(f,world):
 c,b,t=run([f,'--version'],cwd=world,env={'PATH':os.defpath,'LC_ALL':'C','LD_DEBUG':'libs'})
 return [c,b,re.findall(r'calling init: (.*libapt-private.so.0.0)\s*$',t,re.M)]
out={}
for group,file in [('normalB','result.json'),('extended','cases.json')]:
 world=a.reference/group
 spec=json.loads((world/file).read_text())
 if group=='normalB':spec=spec['cases']
 for name,item in spec.items():
  src=world/name/'source';org=sha(src);assert org==item['source']['sha']
  ops=[('set',['--set-rpath','GLIBCXX_3.4.32'],item['set']),('remove',['--remove-rpath'],item['remove'])] if group=='normalB' else [('B',['--set-rpath',item['request']],item['B'])]
  for k,argv,prior in ops:
   key=f'{group}-{name}-{k}';dst=a.out/key;dst.write_bytes(b'untouched')
   cmd=run([a.editor,*argv,'--output',dst,src]);record={'command':cmd}
   ref=prior if group=='extended' else prior.get('emitted',{})
   record['oldCommand']=prior['command']
   if cmd[0]==0:
    dst.chmod(0o755);record.update(sha=sha(dst),native=provider(dst,world))
    record['printed']=run([a.editor,'--print-rpath',dst])
   record['oldSha']=ref.get('sha')
   record['oldNative']=ref.get('native')
   if cmd[0]!=0:assert dst.read_bytes()==b'untouched'
   assert sha(src)==org;out[key]=record
(a.out/'report.json').write_text(json.dumps(out,indent=2)+'\n')
print(len(out),'total',sum(v['command'][0]==0 for v in out.values()),'accepted')
