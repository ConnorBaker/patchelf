import hashlib,json,os,sys,subprocess as sp
from pathlib import Path
def ledger(work,lower,sdk):
 data={}
 def visit(path):
  root=lower if path.is_relative_to(lower) else work
  name='.'.join(path.relative_to(root).with_suffix('').parts)
  if name in data:return name
  src=path.with_suffix('.lean');s=src.read_bytes()
  deps=sp.check_output([sdk/'lean','--deps',src],env=os.environ|{'LEAN_PATH':str(work)+':'+str(lower)},text=True).splitlines()
  data[name]=dict(source=hashlib.sha256(s).hexdigest(),olean=hashlib.sha256(path.read_bytes()).hexdigest(),lines=len(s.splitlines()),deps=[visit(q) for x in deps if (q:=Path(x)).is_relative_to(lower) or q.is_relative_to(work)])
  return name
 visit(work/'Certified.olean')
 return data
if __name__=='__main__':print(json.dumps(ledger(*map(Path,sys.argv[1:])),sort_keys=True,indent=2))
