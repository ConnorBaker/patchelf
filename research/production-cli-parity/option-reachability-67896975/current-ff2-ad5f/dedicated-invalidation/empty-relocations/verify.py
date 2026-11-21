from pathlib import Path
import gzip,json,hashlib,subprocess,os,sys
from concurrent.futures import ThreadPoolExecutor
root=Path(sys.argv[1]).resolve(); old=json.load(gzip.open(sys.argv[2])); sdk=Path(sys.argv[3]).resolve()
q=['Patchelf.Main']; names=set()
while q:
 k=q.pop()
 if k not in names:names.add(k);q.extend(old[k]['direct'])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def node(k):
 f=Path(*k.split('.')); s=(root/f).with_suffix('.lean');rec=old[k]
 deps=subprocess.check_output([sdk/'lean','--deps',f.with_suffix('.lean')],cwd=root,env=dict(os.environ,LEAN_PATH=str(root)),text=True).splitlines()
 actual={'.'.join(Path(path).relative_to(root).with_suffix('').parts) for path in deps if Path(path).is_relative_to(root)}
 assert actual==set(rec['direct']),(k,actual,set(rec['direct']))
 return k,dict(source=sha(s),artifact=sha(s.with_suffix('.olean')),facets={ext:sha(s.with_suffix(ext)) for ext in rec['facets']},direct={m:sha(root/Path(*m.split('.')).with_suffix('.olean')) for m in sorted(actual)},physical=len(s.read_bytes().splitlines()),nonblank=sum(bool(x.strip()) for x in s.read_bytes().splitlines()))
with ThreadPoolExecutor(6) as t:r=dict(t.map(node,sorted(names)))
with gzip.GzipFile(sys.argv[4],'wb',mtime=0) as out:out.write(json.dumps(r,sort_keys=True,separators=(',',':')).encode())
print(len(r),sum(len(x['direct']) for x in r.values()),sum(x['physical'] for x in r.values()),sum(x['nonblank'] for x in r.values()))
