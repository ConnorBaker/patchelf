#!/usr/bin/env python3
"""Three source-validated EHDR pool controls for actual cache compaction."""
import argparse,hashlib,json,os,pathlib,struct,subprocess
p=argparse.ArgumentParser()
for n in ['lib','sdk','cache-imports','f8-imports','out']:p.add_argument('--'+n,required=True,type=pathlib.Path)
a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False);r=pathlib.Path(__file__).resolve().parent
b=a.lib.read_bytes();sh=struct.unpack_from('<Q',b,40)[0];cnt=struct.unpack_from('<H',b,60)[0];oldph=struct.unpack_from('<Q',b,32)[0];pc=struct.unpack_from('<H',b,56)[0]
ns=struct.unpack_from('<IIQQQQIIQQ',b,sh+64*struct.unpack_from('<H',b,62)[0]);names=b[ns[4]:ns[4]+ns[5]]
rows=[struct.unpack_from('<IIQQQQIIQQ',b,sh+64*i)for i in range(cnt)];pi=next(i for i,s in enumerate(rows)if names[s[0]:].split(b'\0')[0]==b'.dynstr')
x=bytearray(b);newph=(len(x)+4095)//4096*4096;x.extend(bytes(newph-len(x)))
programs=bytearray(b[oldph:oldph+56*pc]);programs.extend(bytes(56*(256-pc)));va=0x4000000
for i in range(256):
 if struct.unpack_from('<I',programs,i*56)[0]==6:struct.pack_into('<QQQQQQ',programs,i*56+8,newph,va,va,256*56,256*56,8)
struct.pack_into('<IIQQQQQQ',programs,pc*56,1,4,newph,va,va,256*56,256*56,4096)
x.extend(programs);struct.pack_into('<Q',x,32,newph);struct.pack_into('<H',x,56,256)
for s in rows:
 if s[1]==11:
  for off in range(s[4],s[4]+s[5],24):struct.pack_into('<I',x,off,0)
 if s[1]==6:
  for off in range(s[4],s[4]+s[5],16):
   if struct.unpack_from('<Q',b,off)[0]in[1,14,15,29,0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff]:struct.pack_into('<Q',x,off+8,0)
struct.pack_into('<Q',x,sh+64*pi+8,0)
files=[]
for name,start,size in [('header-terminator',7,50),('header-equal',61,1),('header-interior-change',7,55)]:
 y=bytearray(x);struct.pack_into('<QQ',y,sh+64*pi+24,start,size);f=a.out/(name+'.so');f.write_bytes(y);files.append(f)
env={**os.environ,'LEAN_PATH':f'{r}/lib:{a.cache_imports}:{a.f8_imports}'}
cmd=[str(a.sdk/'bin/lean'),'-DwarningAsError=true','--run',str(r/'source/StrongProbe.lean'),*[str(f)for f in files]]
run=subprocess.run(cmd,env=env,text=True,capture_output=True,check=True)
assert run.stdout.count('source validateBytes=Except.ok ()')==3
assert run.stdout.count('sourceReady PASS; predictedIsValid=false')==1
assert run.stdout.count('sourceReady PASS; predictedIsValid=true')==2
assert run.stdout.count('actual parse=Except.error (Patchelf.Elf.ParseError.strtabMalformed)')==1
q={'scope':'Synthetic metadata source controls; actual source validateBytes, sourceReady and emitted parse. No native/ABI-loader claim.','parent':'30b44de0462e3b6fa05070d0019a794a598461de','inputSHA':hashlib.sha256(b).hexdigest(),'command':cmd,'stdout':run.stdout,'stderr':run.stderr,'files':[]}
for f in files:
 out=pathlib.Path(str(f)+'.drop');q['files'].append({'name':f.name,'sourceSHA':hashlib.sha256(f.read_bytes()).hexdigest(),'emittedSHA':hashlib.sha256(out.read_bytes()).hexdigest()})
(a.out/'results.json').write_text(json.dumps(q,indent=2)+'\n');print(run.stdout)
