from pathlib import Path
import json,hashlib,sys
r=Path(sys.argv[1]);p=r/'sources.json';s=json.loads(p.read_text())
for m in s['modules']:
 b=(r/(m['module']+'.lean')).read_bytes();m.update(sha256=hashlib.sha256(b).hexdigest(),physical=len(b.splitlines()),nonblank=sum(bool(x.strip()) for x in b.splitlines()))
for sc,d in s['counts'].items():
 for k in ('physical','nonblank'):d[k]=sum(m[k] for m in s['modules'] if m['scope']==sc)
p.write_text(json.dumps(s,indent=2)+'\n')
