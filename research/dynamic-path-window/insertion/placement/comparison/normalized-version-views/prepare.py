"""Assemble an isolated comparison over the exact selected optional212 parent catalogue."""
import argparse,hashlib,json,pathlib,shutil
P=pathlib.Path
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--parent',type=P,required=True,help='Parent bundle with build.py, manifest.json and sources/')
ap.add_argument('--out',type=P,required=True,help='New directory; must not already exist')
ap.add_argument('--variant',choices=['normalized','ablation'],required=True)
a=ap.parse_args(); k=P(__file__).resolve().parent;pins=json.loads((k/'pins.json').read_text());src=a.parent
m=json.loads((src/'manifest.json').read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(src/'build.py')==pins['parent_builder']
assert set(m['modules'])==set(pins['parent'])
for name,row in m['modules'].items(): assert sha(src/row['file'])==pins['parent'][name],name
a.out.mkdir(exist_ok=False);(a.out/'sources').mkdir();shutil.copy2(src/'build.py',a.out/'build.py')
for n,r in m['modules'].items():
    original=src/r['file']; copy=original
    if (k/'normalized'/original.name).is_file(): copy=k/'normalized'/original.name
    expected=pins['variant'][n]
    if a.variant=='ablation' and n in pins['ablation']:copy=k/'ablation'/original.name;expected=pins['ablation'][n]
    assert sha(copy)==expected
    shutil.copy2(copy,a.out/r['file']);r['sha256']=expected
    r['owned']=pins['variant_owned'][n] if a.variant=='normalized' else None
(a.out/'manifest.json').write_text(json.dumps(m,indent=2)+'\n')
