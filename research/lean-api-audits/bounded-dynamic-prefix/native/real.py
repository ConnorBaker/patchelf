from pathlib import Path
import os,sys,json,subprocess,hashlib
base,root,cpu,exe=sys.argv[1:];root=Path(root);os.sched_setaffinity(0,{int(cpu)});b=Path(base).read_bytes();old=b'GLIBCXX_3.4.32';new=b'GLIBCXX_3.4.37';assert old in b
files=[root/'realA',root/'realB'];outputs=[];rows=[]
for f,data in zip(files,[b,b.replace(old,new)]):
 f.write_bytes(data);p=subprocess.run([exe,'--print-rpath',f],capture_output=True,check=True);outputs.append(p.stdout.strip().decode());assert not p.stderr
assert outputs==[old.decode(),new.decode()]
for i in range(10):
 for side in (['old','new'] if i%2==0 else ['new','old']):
  proc=subprocess.run([root/side/'bench','cli',*files,'592','256'],capture_output=True,text=True,check=True)
  a,b,*ts=proc.stdout.splitlines();assert [a,b]==['path:'+x for x in outputs]
  for k,s in enumerate(ts):
   wall,cpu_time,check=map(int,s.split());rows.append(dict(round=i,side=side,block=k,reps=256,cpu=cpu_time,wall=wall,checksum=check))
(root/'real.json').write_text(json.dumps(dict(outputs=outputs,files=[hashlib.sha256(p.read_bytes()).hexdigest() for p in files],trials=rows),indent=2))
