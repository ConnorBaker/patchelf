"""Read identical files with the two compiled projects and compare their actual role payloads."""
import argparse, hashlib, json, os, struct, subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for key in ('production','lean','lake','mathlib','imports','controls','sequences','out'):p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args();src=Path(__file__).resolve().parent
out=a.out.resolve();out.mkdir(parents=True)
assert subprocess.check_output(['git','-C',a.production,'rev-parse','HEAD'],text=True).strip()=='091820adeda7f4e1a5459ed698f1f4784e39a041'
files={name:a.controls/name for name in ('original','identical','swapped','addend')}
expected=json.loads((a.controls/'results.json').read_text())
b=bytearray(files['addend'].read_bytes());old=files['identical'].read_bytes()
changed=[i for i,(x,y) in enumerate(zip(old,b,strict=True)) if x!=y]
assert len(changed)==1 and struct.unpack_from('<q',b,changed[0])[0]==1
struct.pack_into('<q',b,changed[0],-1)
neg=out/'negative-addend.elf';neg.write_bytes(b);files['negative-addend']=neg
for name,rec in expected['public_sequences'].items():
 for phase,dig in zip(('source','middle','removed'),rec['sha256'],strict=True):
  f=a.sequences/(name+'.'+phase);assert hashlib.sha256(f.read_bytes()).hexdigest()==dig;files[name+'-'+phase]=f
result={}
for name,f in files.items():
 record={'input_sha256':hashlib.sha256(f.read_bytes()).hexdigest()}
 prefixes=[]
 for who,cmd,cwd,imports in [('production',[a.lean,'--run',src/'ProductionRoleBytes.lean'],a.production,os.pathsep.join(map(str,[a.production/'.lake/build/lib/lean',a.production/'.lake/packages/Cli/.lake/build/lib/lean']))),('research',[a.lake,'env','lean','--run',src/'ResearchRoleBytes.lean'],a.mathlib,str(a.imports.resolve()))]:
  pref=out/(name+'-'+who);prefixes.append(pref)
  env={k:os.environ[k] for k in ('HOME','PATH')};env['LEAN_PATH']=imports
  rec=subprocess.run([*cmd,f,pref],cwd=cwd,env=env,capture_output=True,text=True,timeout=90)
  if rec.returncode:raise RuntimeError((f,who,rec.stderr,rec.stdout))
  record[who]=rec.stdout.strip()
 for tag in ('7','23'):
  left,right=(Path(str(pref)+tag) for pref in prefixes)
  assert left.exists()==right.exists()
  if left.exists():
   raw=left.read_bytes();assert raw==right.read_bytes()
   record[tag]={'size':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
 if name=='negative-addend':assert '-1' in record['research']
 result[name]=record
(out/'results.json').write_text(json.dumps(result,indent=2)+'\n')
