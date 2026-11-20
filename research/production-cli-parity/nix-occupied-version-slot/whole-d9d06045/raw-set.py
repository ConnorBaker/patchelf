from pathlib import Path
import json,sys,subprocess,os,hashlib
old,mid,new,cpp,src,out=map(lambda a:Path(a).resolve(),sys.argv[1:]);out.mkdir(); sha=lambda x:hashlib.sha256(x.read_bytes()).hexdigest()
def run(args,cwd=None):
 r=subprocess.run(args,capture_output=True,timeout=20,cwd=cwd);return [r.returncode,r.stdout.hex(),r.stderr.hex()]
rows={}
for tag,exe in [('fc6',old),('9459',mid),('d9',new),('upstream',cpp)]:
 for mode,ops in [('plain',[]),('debug',['--debug']),('mixed',['--print-rpath'])]:
  dest=out/(tag+'-'+mode+'.elf')
  cmd=run([exe,*ops,'--set-rpath','B','--output',dest,src]);assert cmd[0]==0
  needle=run([cpp,'--print-rpath',dest]);guest=run([dest,'--version'],src.parent);s=src.read_bytes();b=dest.read_bytes()
  rows[tag+'-'+mode]={'command':cmd,'read':needle,'guest':guest,'sha256':sha(dest),'size':len(b),'changes':[[i,s[i],v] for i,v in enumerate(b[:len(s)]) if v!=s[i]][:120],'totalDifferingCommonOffsets':sum(x!=y for x,y in zip(s,b)),'mode':oct(dest.stat().st_mode&511)}
for k in rows:
 print(k,rows[k]['sha256'][:12],rows[k]['read'][:2],rows[k]['guest'][:2],rows[k]['totalDifferingCommonOffsets'])
(out/'observations.json').write_text(json.dumps({'input':sha(src),'sourceGuest':run([src,'--version'],src.parent),'editors':{k:sha(v) for k,v in zip(['fc6','9459','d9','upstream'],[old,mid,new,cpp])},'rows':rows},indent=2)+'\n')
