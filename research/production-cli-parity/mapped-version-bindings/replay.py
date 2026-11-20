#!/usr/bin/env python3
import argparse,hashlib,json,os,pathlib,shutil,struct,subprocess
P=pathlib.Path
ap=argparse.ArgumentParser()
for k in ['source','providers','old','candidate','qemu','sysroot','out']:ap.add_argument('--'+k,type=P,required=True)
a=ap.parse_args();assert not a.out.exists();a.out.mkdir(parents=True)
source=a.source.read_bytes();sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(source)=='9e38df393b01a1d1a5f33728bba4854e4f7607d172b6eba968a10da6ed5f45f6'
# Exact mapping authority is independently reopened by the Lean checker. These
# offsets belong to this pinned sparse i386 fixture, never arbitrary input.
u=lambda b,i:struct.unpack_from('<I',b,i)[0]
h=lambda b,i:struct.unpack_from('<H',b,i)[0]
assert u(source,0x6fc4)==0x6ffffffe and u(source,0x6fcc)==0x6fffffff and u(source,0x6fd4)==0x6ffffff0
assert h(source,0x55a4)==8 and h(source,0x55b6)==8 and h(source,0x55c6)==58
assert u(source,0x55b8)==52 and u(source,0x55c8)==58
(a.out/'a').mkdir()
for name in ['libchoice.so','VER_2']:shutil.copy2(a.providers/name,a.out/'a'/name)
def guest(p,now=False):
 cmd=[a.qemu,'-L',a.sysroot,'-U','LD_PRELOAD','-E',f'LD_LIBRARY_PATH={a.out.resolve()}/a']
 if now:cmd+=['-E','LD_BIND_NOW=1']
 r=subprocess.run([*map(str,cmd),str(p.resolve())],cwd=a.out,env={'PATH':'/usr/bin:/bin','LC_ALL':'C'},capture_output=True,timeout=20)
 return {'exit':r.returncode,'stderr':r.stderr.decode(errors='backslashreplace')}
records={}
for key in ['equivalent','equivalent-weak','different-name','different-hash','different-hidden','raw-index-zero','raw-index-one']:
 b=bytearray(source)
 if key not in ['different-name']:
  b[0x55c0:0x55c4]=b[0x55b0:0x55b4]
  b[0x55c8:0x55cc]=b[0x55b8:0x55bc]
 if key=='equivalent-weak':struct.pack_into('<H',b,0x55c4,2)
 if key=='different-hash':struct.pack_into('<I',b,0x55c0,u(b,0x55c0)^1)
 if key=='different-hidden':struct.pack_into('<H',b,0x55c6,0x803a)
 if key.startswith('raw-index-'):
  # Independent storage lets special index tests leave vn_file readable.
  struct.pack_into('<I',b,0x6fd8,0x85e0)
  struct.pack_into('<HH',b,0x55e0,0,0 if key.endswith('zero') else 1)
 src=a.out/(key+'.in');src.write_bytes(b);src.chmod(0o755)
 item={'source':sha(b),'before':guest(src),'before_now':guest(src,True),'editors':{}}
 for name,exe in [('old',a.old),('new',a.candidate)]:
  dst=a.out/(key+'.'+name);dst.write_bytes(b'UNCHANGED');dst.chmod(0o755)
  r=subprocess.run([str(exe),'--replace-needed','libchoice.so','VER_2','--output',str(dst),str(src)],capture_output=True,timeout=30)
  v=dst.read_bytes();d={'status':r.returncode,'stderr':r.stderr.decode(errors='backslashreplace'),'output':sha(v)}
  if r.returncode==0:
   d.update(changed_bytes=[i for i,(x,y) in enumerate(zip(b,v)) if x!=y],after=guest(dst),after_now=guest(dst,True),pointer=u(v,0x6fd8),provider_word=u(v,0x55a4),versym1=h(v,0x5000+(u(v,0x6fd8)-0x8000)+2),size=len(v))
  else:assert v==b'UNCHANGED'
  item['editors'][name]=d
 assert src.read_bytes()==b
 for mode in ['before','before_now']:
  assert item[mode]['exit']==(1 if key=='different-hash' else 35),(key,mode,item[mode])
 for name,d in item['editors'].items():
  expected=0 if key in ['raw-index-zero','raw-index-one'] or (name=='new' and key in ['equivalent','equivalent-weak']) else 1
  assert d['status']==expected,(key,name,d)
  if not expected:
   assert d['after']['exit']==88 and d['after_now']['exit']==88,(key,name,d)
   assert d['size']==len(source)
   if key.startswith('equivalent'):
    assert d['pointer']==0x85a2 and d['versym1']==58 and d['provider_word']==58
    assert d['changed_bytes']==[0x3f58,0x55a4,0x6f58]
 records[key]=item
# Startup WEAK is independent of selecting the version slot for the live import.
def elfhash(bs):
 h=0
 for c in bs:
  h=(h<<4)+c;g=h&0xf0000000
  if g:h^=g>>24
  h&=~g
 return h
for weak in [0,2]:
 b=bytearray(source);name=bytes(b[0x5015:]).split(b'\0')[0]
 struct.pack_into('<IHHI',b,0x55c0,elfhash(name),weak,58,21)
 src=a.out/f'startup-{weak}.in';src.write_bytes(b);src.chmod(0o755)
 records[f'startup-{weak}']={'source':sha(b),'queried_aux_index':8,'unused_requirement_name':name.decode(),'guest':guest(src),'now':guest(src,True)}
assert records['startup-0']['guest']['exit']==1 and records['startup-0']['now']['exit']==1
assert records['startup-2']['guest']['exit']==35 and records['startup-2']['now']['exit']==35
# An unchecked publication with distinct VER_2 changes the live request and fails.
b=bytearray((a.out/'different-name.in').read_bytes())
for pos,value in [(0x3f58,31),(0x55a4,58),(0x6f58,58)]:b[pos]=value
unchecked=a.out/'unchecked-version-drift';unchecked.write_bytes(b);unchecked.chmod(0o755)
records['unchecked-version-drift']={'source':sha(b),'lazy':guest(unchecked),'now':guest(unchecked,True)}
assert records['unchecked-version-drift']['lazy']['exit']==127
assert records['unchecked-version-drift']['now']['exit']==127
assert 'version VER_2' in records['unchecked-version-drift']['lazy']['stderr']
report={'source':sha(source),'old':sha(a.old.read_bytes()),'candidate':sha(a.candidate.read_bytes()),'qemu':sha(a.qemu.read_bytes()),'cases':records}
(a.out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
