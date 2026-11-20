#!/usr/bin/env python3
"""Actual typed-cache source counter; no native build or execution.
Inputs are explicit so the probe can be moved to a clean scratch directory.
"""
import argparse, hashlib, json, os, pathlib, shutil, struct, subprocess
p=argparse.ArgumentParser()
p.add_argument('--lib',required=True,type=pathlib.Path)
p.add_argument('--sdk',required=True,type=pathlib.Path)
p.add_argument('--cache-imports',required=True,type=pathlib.Path)
p.add_argument('--f8-imports',required=True,type=pathlib.Path)
p.add_argument('--out',required=True,type=pathlib.Path)
a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False)
r=pathlib.Path(__file__).resolve().parent
original=a.out/'original.so';shutil.copyfile(a.lib,original)
env={**os.environ,'LEAN_PATH':f'{r}/lib:{a.cache_imports}:{a.f8_imports}'}
def run(source,files):
 c=[str(a.sdk/'bin/lean'),'-DwarningAsError=true','--run',str(r/'source'/source),*[str(x) for x in files]]
 q=subprocess.run(c,env=env,text=True,capture_output=True,check=True)
 return {'command':c,'stdout':q.stdout,'stderr':q.stderr}
base=run('Inspect.lean',[original]);b=original.read_bytes();out=pathlib.Path(str(original)+'.drop').read_bytes()
sh=struct.unpack_from('<Q',b,40)[0];count=struct.unpack_from('<H',b,60)[0]
ns=struct.unpack_from('<IIQQQQIIQQ',b,sh+64*struct.unpack_from('<H',b,62)[0]);names=b[ns[4]:ns[4]+ns[5]]
rows=[struct.unpack_from('<IIQQQQIIQQ',b,sh+64*i)for i in range(count)]
pi=next(i for i,s in enumerate(rows)if names[s[0]:].split(b'\0')[0]==b'.dynstr')
last=next(j for j in range(sh,len(b))if b[j]==0 and out[j]!=0)
x=bytearray(b)
for s in rows:
 if s[1]==11:
  for off in range(s[4],s[4]+s[5],24):struct.pack_into('<I',x,off,0)
 if s[1]==6:
  for off in range(s[4],s[4]+s[5],16):
   tag=struct.unpack_from('<Q',b,off)[0]
   if tag in [1,14,15,29,0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff]:struct.pack_into('<Q',x,off+8,0)
struct.pack_into('<QQ',x,sh+64*pi+24,sh,last-sh+1)
mutant=a.out/'pool-alias.so';mutant.write_bytes(x)
probe=run('Inspect.lean',[mutant]);frames=run('SourceFrames.lean',[original,mutant])
assert 'sourceReady PASS originalValid=true nextIsValid=false; strtabs=false' in probe['stdout']
assert 'frame=true' in frames['stdout'] and 'frame=false' in frames['stdout']
hashfile=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
result={'scope':'Typed original IsValid + current sourceReady do not imply emitted IsValid. Synthetic nominal section alias; no ABI/native-loader claim.','baseline':base,'counter':probe,'sourceFrames':frames,'sourceSHA':hashfile(original),'counterSHA':hashfile(mutant),'emittedSHA':hashfile(pathlib.Path(str(mutant)+'.drop')),'lastByte':{'position':last,'source':x[last],'emitted':pathlib.Path(str(mutant)+'.drop').read_bytes()[last]},'pool':{'section':pi,'offset':sh,'size':last-sh+1}}
(a.out/'results.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result['lastByte']))
