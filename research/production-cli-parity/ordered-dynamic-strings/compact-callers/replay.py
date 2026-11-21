#!/usr/bin/env python3
"""Bounded proof-only replay; --lib is the coherent selected cf186 command tier."""
import argparse,pathlib,hashlib,json,subprocess,tempfile,os
p=argparse.ArgumentParser();p.add_argument('--lib',required=True,type=pathlib.Path);p.add_argument('--sdk',required=True,type=pathlib.Path);a=p.parse_args()
here=pathlib.Path(__file__).resolve().parent
records=json.loads((here/'bindings.json').read_text())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory(prefix='compact-callers-replay-') as td:
 t=pathlib.Path(td);env=dict(os.environ,LEAN_PATH=f'{t}:{a.lib}',PATH=f'{a.sdk}:'+os.environ['PATH'])
 for m,r in records.items():
  if not m.startswith('Patchelf.'):continue
  f=a.lib/(m.replace('.','/')+'.lean')
  assert sha(f)==r['source'] and sha(f.with_suffix('.olean'))==r['artifact'],m
  deps=subprocess.check_output([a.sdk/'lean','--deps',f],env=env,text=True).splitlines()
  actual={str(pathlib.Path(x).relative_to(a.lib).with_suffix('')).replace('/','.') for x in deps if pathlib.Path(x).is_relative_to(a.lib)}
  assert actual==set(r['deps']),(m,actual,set(r['deps']))
 for m in ['CompactPair','Readback','Cases']:
  f=t/(m+'.lean');f.write_bytes((here/f.name).read_bytes())
  out=subprocess.check_output([a.sdk/'lean','--root',t,'-DwarningAsError=true','-o',f.with_suffix('.olean'),f],env=env,text=True)
  assert sha(f.with_suffix('.olean'))==records[m]['artifact'],m
  if out:print(out,end='')
 for m in ['CompactPair','Readback','Cases']:
  subprocess.run([a.sdk/'leanchecker',m],env=env,check=True)
 print('PASS: 142 frozen product sources/artifacts/import sets; 3 fresh research modules; 3 kernels.')
