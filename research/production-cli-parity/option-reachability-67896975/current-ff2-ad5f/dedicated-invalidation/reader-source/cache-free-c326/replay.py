#!/usr/bin/env python3
import gzip,json,os,subprocess,sys
from pathlib import Path
packet=Path(__file__).resolve().parent
sdk=Path(sys.argv[1]).resolve(); out=Path(sys.argv[2]).resolve()
out.mkdir(exist_ok=False); src=out/'source'; lib=out/'lib'; src.mkdir();lib.mkdir()
texts=json.load(gzip.open(packet/'sources.json.gz'))
ledger=json.load(gzip.open(packet/'CacheFreeSource-bindings.json.gz'))
for name,text in texts.items():
 p=src.joinpath(*name.split('.')).with_suffix('.lean');p.parent.mkdir(parents=True,exist_ok=True);p.write_text(text)
env=dict(os.environ,LEAN_PATH=str(lib),PATH=str(sdk)+':'+os.environ['PATH'])
done=set()
def build(name):
 if name in done:return
 for dep in ledger[name]['deps']:build(dep)
 rel=Path(*name.split('.'));dest=lib/rel.with_suffix('.olean');dest.parent.mkdir(parents=True,exist_ok=True)
 subprocess.run([str(sdk/'lean'),'-DwarningAsError=true','-o',str(dest),str(rel.with_suffix('.lean'))],cwd=src,env=env,check=True)
 done.add(name)
build('CacheFreeSource')
subprocess.run([str(sdk/'leanchecker'),'CacheFreeSource'],env=env,check=True)
