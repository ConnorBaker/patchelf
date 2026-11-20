#!/usr/bin/env python3
"""Replay the retained mixed-query grid; build the product separately."""
import argparse,hashlib,json,os,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--fixture-root',required=True,type=Path);p.add_argument('--output',required=True,type=Path)
p.add_argument('--exe',type=Path);p.add_argument('--lean',type=Path);p.add_argument('--lean-root',type=Path);a=p.parse_args()
w=Path(__file__).resolve().parent; receipt=json.loads((w/'receipt.json').read_text());a.output.mkdir(parents=True,exist_ok=True)
assert not any(a.output.iterdir()),'output directory must be empty'
env=os.environ.copy()
if a.exe:cmd=[str(a.exe.resolve())]
else:
 assert a.lean and a.lean_root,'provide --exe or --lean and --lean-root'
 root=a.lean_root.resolve();env['LEAN_PATH']=str(root/'.lake/build/lib/lean')+':'+str(root/'.lake/packages/Cli/.lake/build/lib/lean');cmd=[str(a.lean.resolve()),'--run',str(w/'Run.lean')]
rows=[]
for old in json.loads((w/'controls.json').read_text()):
 rel=next(k for k in receipt['inputs'] if Path(k).name==old['case']);src=(a.fixture_root/rel).resolve();before=src.read_bytes();assert hashlib.sha256(before).hexdigest()==receipt['inputs'][rel]
 mode=old['mode'];dst=(a.output/(src.name+'-'+mode)).resolve();dst.write_bytes(b'sentinel')
 args=['--print-rpath']+([] if mode=='plain' else ['--set-os-abi','linux'] if mode=='print-write' else ['--set-rpath','B'])
 r=subprocess.run(cmd+args+['--output',str(dst),str(src)],env=env,cwd=src.parent,capture_output=True,timeout=120)
 assert (r.returncode,r.stdout.hex())==(old['rc'],old['stdout']),(rel,mode,r.returncode,r.stdout,r.stderr)
 after=dst.read_bytes();assert src.read_bytes()==before
 if mode=='print-write' and r.returncode==0:assert after==before[:7]+bytes([3])+before[8:]
 rows.append({'source':rel,'mode':mode,'rc':r.returncode,'stdout':r.stdout.hex(),'stderr':r.stderr.hex(),'output':hashlib.sha256(after).hexdigest()})
(a.output/'results.json').write_text(json.dumps(rows,indent=2)+'\n');print(f'{len(rows)} command cases passed')
