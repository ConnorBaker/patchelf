from pathlib import Path
import hashlib,json,re
w=Path(__file__).resolve().parent;p=Path('/tmp/patchelf-integrated-gnu-raw-yYHkxN7D')
manifest=json.loads((w/'final-source-manifest.json').read_text());parent=json.loads((p/'compilation-inputs.json').read_text());cat={m:p/'source/lean'/Path(*m.split('.')).with_suffix('.lean') for m in parent['modules']};cat.update({i['module']:w/'sources'/(i['module']+'.lean') for i in manifest['modules']});seen=set();outside=set()
def walk(m):
 if m in seen:return
 if m not in cat:outside.add(m);return
 seen.add(m)
 for line in cat[m].read_text().splitlines():
  hit=re.match(r'\s*(?:public\s+)?import\s+(.+)',line.split('--',1)[0])
  if hit:
   for d in hit.group(1).split():walk(d)
walk('QualifyControls')
cone={m:{'source':str(cat[m]),'sha256':hashlib.sha256(cat[m].read_bytes()).hexdigest(),'physical':len(cat[m].read_text().splitlines()),'nonblank':sum(bool(x.strip()) for x in cat[m].read_text().splitlines())} for m in sorted(seen)}
r={'root':'QualifyControls','modules':len(cone),'physical':sum(v['physical'] for v in cone.values()),'nonblank':sum(v['nonblank'] for v in cone.values()),'external_sdk_imports':sorted(outside),'sources':cone};(w/'whole-source-cone.json').write_text(json.dumps(r,indent=2)+'\n');print({k:v for k,v in r.items() if k!='sources'})
