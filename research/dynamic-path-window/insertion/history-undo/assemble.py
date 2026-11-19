#!/usr/bin/env python3
"""Add the two frozen history leaves to a pinned, source-only parent bundle."""
import argparse,hashlib,json,pathlib,shutil
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--parent',required=True,type=pathlib.Path)
p.add_argument('--out',required=True,type=pathlib.Path)
a=p.parse_args();here=pathlib.Path(__file__).resolve().parent
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
h=json.loads((here/'handoff.json').read_text());m=json.loads((a.parent/'manifest.json').read_text())
assert sha(a.parent/'manifest.json')==h['ordinary_parent']['manifest_sha256'],'requires selected ordinary313 source bundle'
for name,v in m['modules'].items():assert sha(a.parent/v['file'])==v['sha256'],name
assert not a.out.exists(),'output must be new'
shutil.copytree(a.parent,a.out)
for name,deps in [('EditWithUndo',['UsefulInsertion']),('HistoryUndoMain',['EditWithUndo','QualifyInsertion'])]:
 v=h['files'][name];src=here/'sources'/(name+'.lean');assert sha(src)==v['sha256'],name
 shutil.copy2(src,a.out/'sources'/src.name)
 m['modules'][name]={'file':'sources/'+src.name,'sha256':v['sha256'],'dependencies':deps,'owned':v['owned']}
for key in ['roots','main_modules']:
 if 'HistoryUndoMain' not in m[key]:m[key].append('HistoryUndoMain')
(a.out/'manifest.json').write_text(json.dumps(m,indent=2)+'\n')
shutil.copy2(here/'replay-history-undo.py',a.out/'replay-history-undo.py')
print(a.out/'manifest.json')
