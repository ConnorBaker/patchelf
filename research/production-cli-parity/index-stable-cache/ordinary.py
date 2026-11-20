#!/usr/bin/env python3
import argparse,hashlib,json,os,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('lean');p.add_argument('imports');p.add_argument('cli_imports');p.add_argument('controls',type=Path);p.add_argument('request');p.add_argument('out',type=Path);a=p.parse_args();a.out.mkdir()
env={**os.environ,'LEAN_PATH':a.imports+':'+a.cli_imports};results=[]
for source_name in ['edge-info-erased','edge-link-erased','symbol-edge-erased']:
 for build in [False,True]:
  src=a.controls/(source_name+'.so');dst=a.out/(source_name+('-build' if build else '')+'.so');sentinel=b'unchanged destination';dst.write_bytes(sentinel)
  before=hashlib.sha256(src.read_bytes()).hexdigest()
  args=['--set-rpath',a.request]+(['--build-resolution-cache'] if build else [])+['--output',str(dst),str(src)]
  cmd=[a.lean,'--run',str(Path(__file__).with_name('FlagsCheck.lean'))]+args
  r=subprocess.run(cmd,env=env,capture_output=True,text=True)
  unchanged=dst.read_bytes()==sentinel;source_same=hashlib.sha256(src.read_bytes()).hexdigest()==before
  results.append(dict(case=source_name,build=build,status=r.returncode,source_sha256=before,source_unchanged=source_same,destination_unchanged=unchanged,stdout=r.stdout,stderr=r.stderr))
  assert r.returncode!=0 and unchanged and source_same,results[-1]
(a.out/'results.json').write_text(json.dumps(results,indent=2)+'\n');print(f'{len(results)} whole ordinary SET/SET+build declined without publication')
