#!/usr/bin/env python3
"""Small coherent proof reverse; requires the recorded immutable lower prefix."""
from pathlib import Path
import argparse, gzip, hashlib, json, os, shutil, subprocess, tempfile
P=Path(__file__).resolve().parent
NAMES=['InstallReader','ScalarRead','RowDecoder','AppendRow','AppendWrite','Source']
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--lib',type=Path,required=True);ap.add_argument('--sdk',type=Path,required=True);ap.add_argument('--repo',type=Path,required=True);a=ap.parse_args()
 old=json.loads(gzip.decompress((P/'bindings.json.gz').read_bytes()));lib=a.lib.resolve();sdk=a.sdk.resolve()
 assert H(sdk/'lean')==json.loads((P/'cost.json').read_text())['sdkLean']
 for name,row in old.items():
  if name in NAMES:continue
  stem=lib/name.replace('.','/')
  for ext,key in [('.lean','source'),('.olean','artifact')]:assert H(Path(str(stem)+ext))==row[key],(name,ext)
  for ext,h in row['facets'].items():assert H(Path(str(stem)+ext))==h,(name,ext)
  for dep,h in row['direct'].items():assert H(lib/(dep.replace('.','/')+'.olean'))==h,(name,dep)
 with tempfile.TemporaryDirectory(prefix='i386-row-replay-') as tmp:
  w=Path(tmp);env=os.environ.copy();env['LEAN_PATH']=str(w)+':'+str(lib);env['PATH']=str(sdk)+os.pathsep+env.get('PATH','')
  for name in NAMES:
   shutil.copyfile(P/(name+'.lean'),w/(name+'.lean'))
   subprocess.run([str(sdk/'lean'),'-o',name+'.olean',name+'.lean'],cwd=w,env=env,check=True)
   assert H(w/(name+'.lean'))==old[name]['source'];assert H(w/(name+'.olean'))==old[name]['artifact']
   direct={}
   for line in subprocess.check_output([str(sdk/'lean'),'--deps',name+'.lean'],cwd=w,env=env,text=True).splitlines():
    p=Path(line)
    if p.is_relative_to(w):dep=str(p.relative_to(w).with_suffix('')).replace('/','.')
    elif p.is_relative_to(lib):dep=str(p.relative_to(lib).with_suffix('')).replace('/','.')
    else:continue
    direct[dep]=H(p)
   assert direct==old[name]['direct'],name
  subprocess.run([str(sdk/'leanchecker'),'Source'],cwd=w,env=env,check=True)
  fixture=subprocess.check_output(['git','-C',str(a.repo),'show','2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386'])
  assert hashlib.sha256(fixture).hexdigest()=='abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70'
  (w/'source.elf').write_bytes(fixture);shutil.copyfile(P/'Cases.lean',w/'Cases.lean')
  result=subprocess.check_output([str(sdk/'lean'),'--run','Cases.lean','source.elf'],cwd=w,env=env,text=True)
  assert result==(P/'cases.log').read_text();print(result,end='')
 print('PASS: six fresh source/artifact pairs; 13-module coherent closure; kernel; six controls; scratch retired')
if __name__=='__main__':main()
