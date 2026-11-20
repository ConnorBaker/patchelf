from pathlib import Path
import json,sys
src,old,new,prod,sdk=map(Path,sys.argv[1:])
r=json.loads((src/'result.json').read_text());p=json.loads(old.read_text())
roots={'research':src/'olean','sdk':sdk/'lib/lean','Cli':prod/'.lake/packages/Cli/.lake/build/lib/lean','production':prod/'.lake/build/lib/lean'}
for n,v in r['built'].items():
 v['bindings']={next(g+':'+Path(k).relative_to(b).as_posix() for g,b in roots.items() if Path(k).is_relative_to(b)):h for k,h in v['bindings'].items()}
for n in r['shared']:r['built'][n]=p['built'][n] | {'reused':True}
new.write_text(json.dumps(r,indent=2)+'\n')
