import hashlib,re
from pathlib import Path
def sha(x):return hashlib.sha256(x).hexdigest()
def report(d,t):
 observed={x.split('\t')[0]:x.split('\t')[1:]for x in (d/('observe-'+t+'.log')).read_text().splitlines()}
 log=(d/('grid-'+t+'.log')).read_text().replace(str(d),'$STAGE')
 result={}
 for line in (d/(t+'.tsv')).read_text().splitlines():
  key,*args=line.split('\t');src=Path(args[-1]);dst=Path(args[-2]);match=re.search('^BEGIN '+re.escape(key)+'\n(.*?)^END '+re.escape(key)+r' (\d+)$',log,re.S|re.M)
  assert match,key
  diagnostic,rc=match.groups();rc=int(rc);buf=dst.read_bytes()
  assert (buf==b'SENTINEL')==(rc!=0),key
  if rc:assert dst.stat().st_mode & 0o777==0o640,key
  result[key]=dict(argv=args[:-2]+['DEST',src.name],source=sha(src.read_bytes()),status=rc,diagnostic=diagnostic.splitlines(),output=sha(buf),mode=oct(dst.stat().st_mode&0o777),observations=observed.get(key))
 return result
