"""Hash every source, compiled interface and actual project import used by the ordinal proof leaves."""
import hashlib,json,os,subprocess,sys
from pathlib import Path
def main():
 w,sdk,lower=map(Path,sys.argv[1:4]);extra=os.environ.get('EXTRA_LEAN_PATH','')
 env=os.environ|dict(LEAN_PATH=os.pathsep.join(map(str,[w,lower]))+os.pathsep+extra,PATH=str(sdk)+os.pathsep+os.environ['PATH'])
 digest=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
 result={}
 for src in sorted(w.glob('*.lean')):
  art=src.with_suffix('.olean')
  if not art.is_file():continue
  deps={}
  for f in map(Path,subprocess.check_output([sdk/'lean','--deps',src.name],cwd=w,env=env,text=True).splitlines()):
   for origin in (w,lower):
    if f.is_relative_to(origin):
     deps['.'.join(f.relative_to(origin).with_suffix('').parts)]=digest(f);break
  result[src.stem]=dict(source=digest(src),artifact=digest(art),physical=len(src.read_bytes().splitlines()),imports=deps)
 print(json.dumps(result,sort_keys=True,indent=2))
if __name__=='__main__':main()
