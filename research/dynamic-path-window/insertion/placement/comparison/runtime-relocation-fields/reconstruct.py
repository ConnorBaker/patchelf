#!/usr/bin/env python3
"""Reconstruct exact project sources only; requires the repository's Git objects."""
import argparse,hashlib,io,json,pathlib,subprocess,tarfile
p=argparse.ArgumentParser();p.add_argument('--repo',type=pathlib.Path,required=True);p.add_argument('--out',type=pathlib.Path,required=True);p.add_argument('--catalogue',type=pathlib.Path);a=p.parse_args();here=pathlib.Path(__file__).resolve().parent
catalogue=a.catalogue or here/'sources.json';here=catalogue.resolve().parent;selection=json.loads(catalogue.read_text());parent=json.loads((here/selection['parent']).read_text());selected=selection['modules'];a.out.mkdir(parents=True,exist_ok=False);archives={}
for name,e in (parent['modules']|selected).items():
 if name in selected:b=(here/e['file']).read_bytes();wanted=e['sha256']
 elif 'file' in e:b=subprocess.check_output(['git','show',parent['commit']+':'+e['file']],cwd=a.repo);wanted=e['source']
 else:
  path=e['archive']
  if path not in archives:archives[path]=tarfile.open(fileobj=io.BytesIO(subprocess.check_output(['git','show',parent['commit']+':'+path],cwd=a.repo)),mode='r:*')
  b=archives[path].extractfile(e['member']).read();wanted=e['source']
 assert hashlib.sha256(b).hexdigest()==wanted,name
 (a.out/(name+'.lean')).write_bytes(b)
print(json.dumps({'sources':len(parent['modules']|selected),'output':str(a.out)}))
