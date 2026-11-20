from pathlib import Path
import re,json,hashlib,argparse
ap=argparse.ArgumentParser();ap.add_argument('--source',required=True,type=Path);ap.add_argument('--root',default='Patchelf.Main');ap.add_argument('--out',required=True,type=Path);a=ap.parse_args();seen={};todo=[a.root]
assert (a.source/(a.root.replace('.','/')+'.lean')).is_file()
while todo:
 name=todo.pop()
 if name in seen:continue
 f=a.source/(name.replace('.','/')+'.lean')
 if not f.is_file():
  if name.startswith('Patchelf'):raise RuntimeError(name)
  continue
 b=f.read_bytes();s=b.decode();ls=s.splitlines();deps=re.findall(r'^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)',s,re.M);seen[name]=dict(module=name,physical=len(ls),nonblank=sum(bool(l.strip()) for l in ls),sha256=hashlib.sha256(b).hexdigest(),imports=deps);todo.extend(deps)
r=dict(method='Exact current source import headers, including public meta import; external SDK/Cli excluded; not an artifact-rebinding or fresh CLI claim',root=a.root,modules=len(seen),physical=sum(r['physical'] for r in seen.values()),nonblank=sum(r['nonblank'] for r in seen.values()),rows=sorted(seen.values(),key=lambda x:x['module']))
a.out.write_text(json.dumps(r,indent=2)+'\n');print({k:v for k,v in r.items() if k!='rows'})
