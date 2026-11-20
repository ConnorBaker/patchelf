"""Compare two actual DT_JMPREL table choices and an ordered symbol substitution."""
from pathlib import Path
import argparse, hashlib, json, os, shutil, struct, subprocess
p=argparse.ArgumentParser()
for key in ("caller","provider","writer","sequences","lake","imports","mathlib","out"):p.add_argument("--"+key,type=Path,required=True)
a=p.parse_args();d=a.out.resolve();d.mkdir(parents=True,exist_ok=False);source=Path(__file__).resolve().parent
sha=lambda x:hashlib.sha256(x.read_bytes()).hexdigest()
assert sha(a.caller)=="3c374a99c754c3d0e3e986bbd7fb35cbab4bd473efdd340fb1b5c8e919ec6adc"
assert sha(a.provider)=="b4966caadc2dc146fb5189beb560aec09f3a418030cc897857048e2077b98e89"
b=bytearray(a.caller.read_bytes()); assert b[:6]==b'\x7fELF\x02\x01'
u=struct.unpack_from;p=struct.pack_into
sh=u('<Q',b,40)[0];stride,n,name=u('<HHH',b,58)
sections=[u('<IIQQQQIIQQ',b,sh+i*stride) for i in range(n)]
names=sections[name];pool=b[names[4]:names[4]+names[5]]
by={bytes(pool[s[0]:].split(b'\0',1)[0]):s for s in sections}
old,other,dynamic=map(by.get,[b'.rela.plt',b'.alternate',b'.dynamic'])
symtab=sections[old[6]]; strings=sections[symtab[6]]
rows=bytes(b[old[4]:old[4]+old[5]])
ref=[i for i in range(dynamic[4],dynamic[4]+dynamic[5],16) if u('<qQ',b,i)==(23,old[3])]
assert len(ref)==1 and 0<len(rows)<=other[5] and len(rows)%24==0
b[other[4]:other[4]+len(rows)]=rows
def save(tag):
 f=d/tag;f.write_bytes(b);f.chmod(0o755);return f
orig=save('original');p('<Q',b,ref[0]+8,other[3]); identical=save('identical')
infos={}
for i in range(0,len(rows),24):
 info=u('<Q',rows,i+8)[0]; off=strings[4]+u('<I',b,symtab[4]+24*(info>>32))[0]
 infos[bytes(b[off:b.index(0,off)])]=(other[4]+i+8,info)
i,first=infos[b'first_provider']; j,second=infos[b'second_provider']
p('<Q',b,i,second);p('<Q',b,j,first);swapped=save('swapped')
p('<Q',b,i,first);p('<Q',b,j,second)
p('<Q',b,i+8,u('<Q',b,i+8)[0]+1); changed=save('addend')
shutil.copyfile(a.provider,d/'libboth.so')
env={k:os.environ[k] for k in ('PATH','HOME')};env['LEAN_PATH']=str(a.imports.resolve())
def lean(module,*args):
 r=subprocess.run([a.lake,'env','lean','--run',module,*args],cwd=a.mathlib,env=env,check=False,capture_output=True,text=True,timeout=90)
 if r.returncode: raise RuntimeError(r.stderr.strip())
 return r.stdout.strip()
def cmp(left,right):return lean(source/'CompareRoleOperands.lean',left,right)
pair={}
for name,f,expect in [('identical',identical,'geometry=false rows=true names=true eager=true projection=true'),('swapped',swapped,'geometry=false rows=false names=false'),('addend',changed,'geometry=false rows=false names=true eager=true projection=false')]:
 left=orig if name=='identical' else identical
 pair[name]=cmp(left,f)
 assert expect in pair[name],pair[name]
cases={}
for f,expect in ((orig,11),(identical,11),(swapped,22)):
 m=d/(f.name+'-middle');o=d/(f.name+'-removed')
 try:
  writer=lean(a.writer,f,'$ORIGIN/lib',m,o)
 except RuntimeError as e:
  writer=str(e)
  assert 'fresh RUNPATH violates elected observation profile' in writer and 'stale source GOT0' in writer
  assert not m.exists() and not o.exists()
 native={}
 for mode in ('default','immediate'):
  ne={'LD_LIBRARY_PATH':str(d)}
  if mode=='immediate':ne['LD_BIND_NOW']='1'
  rc=subprocess.run([f],env=ne,capture_output=True,timeout=10).returncode
  assert rc==expect,(f,mode,rc)
  native[mode]=rc
 cases[f.name]={'sha256':sha(f),'run':writer,'native':native}
profiles={}
receipts=json.loads((source.parent/'evidence/fixed-eleven.json').read_text());fixed=d/'fixed';fixed.mkdir()
for name in ('apt','bluetooth','no-spare'):
 receipt=next(item for item in receipts if item['case']==name); assert receipt['pass'] and receipt['exit']==0
 fs=[fixed/(name+'.'+ext) for ext in ('source','middle','removed')]
 shutil.copyfile(a.sequences/(name+'.source'),fs[0]); assert sha(fs[0])==receipt['source_sha256']
 lean(a.writer,fs[0],bytes.fromhex(receipt['request_utf8_hex']).decode(),*fs[1:])
 dig=[sha(f) for f in fs];assert dig==[receipt[key] for key in ('source_sha256','middle_sha256','output_sha256')]
 compared=[cmp(fs[0],f) for f in fs[1:]];assert all('projection=true' in line for line in compared)
 profiles[name]={'request':bytes.fromhex(receipt['request_utf8_hex']).decode(),'sha256':dig,'readback':compared}
result={'caller':sha(a.caller),'provider':sha(a.provider),'requests':'$ORIGIN/lib','addresses':[old[3],other[3]],'table_bytes':len(rows),'symbol_ordinals':[first>>32,second>>32],'counterexamples':pair,'alternate_tables':cases,'public_sequences':profiles,'addend_sha256':sha(changed)}
(d/'results.json').write_text(json.dumps(result,indent=2)+'\n')
