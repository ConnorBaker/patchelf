#!/usr/bin/env python3
"""Make stripping controls and independently inspect DYNAMIC/GOT file referents."""
import argparse,hashlib,json,pathlib,struct,subprocess
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--input',required=True,type=pathlib.Path)
p.add_argument('--strip',required=True,type=pathlib.Path)
p.add_argument('--out',required=True,type=pathlib.Path)
a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False)
sha=lambda x:hashlib.sha256(x).hexdigest()
s=a.input.read_bytes();assert sha(s)=='a471922cf522134cbaa8d9d9140889bf4194e93cf02df5d65d99e1145fbb3635'
original=a.out/'original.elf';original.write_bytes(s)
x=subprocess.run([str(a.strip.resolve()),'--strip-all','-o',str(a.out/'stripped.elf'),str(original)],capture_output=True,text=True)
(a.out/'strip.log').write_text(x.stdout+x.stderr);assert x.returncode==0,x.stderr
n=bytearray(s);struct.pack_into('<Q',n,40,0)
for off in (58,60,62):struct.pack_into('<H',n,off,0)
(a.out/'no-section-header.elf').write_bytes(n)
def inspect(b):
 assert b[:6]==b'\x7fELF\x02\x01'
 phoff,shoff=struct.unpack_from('<QQ',b,32);pn=struct.unpack_from('<H',b,56)[0];sn,si=struct.unpack_from('<HH',b,60)
 programs=[struct.unpack_from('<IIQQQQQQ',b,phoff+56*i) for i in range(pn)]
 dyns=[p for p in programs if p[0]==2];assert len(dyns)==1;dyn=dyns[0]
 dynamic=[]
 for off in range(dyn[2],dyn[2]+dyn[5],16):
  t,v=struct.unpack_from('<QQ',b,off)
  if t==0:break
  dynamic.append((t,v))
 def mapped(va):
  owners=[p[2]+va-p[3] for p in programs if p[0]==1 and p[3]<=va and va+8<=p[3]+p[5]]
  assert len(owners)==1;off=owners[0];assert off+8<=len(b)
  return {'address':va,'offset':off,'value':struct.unpack_from('<Q',b,off)[0]}
 plt=[v for t,v in dynamic if t==3];assert len(plt)<=1
 rows=[struct.unpack_from('<IIQQQQIIQQ',b,shoff+64*i) for i in range(sn)] if shoff and sn else []
 names=b[rows[si][4]:rows[si][4]+rows[si][5]] if rows else b''
 got=[]
 for r in rows:
  name=names[r[0]:].split(b'\0')[0].decode()
  if name in ('.got','.got.plt'):got.append({'name':name,**mapped(r[3])})
 return {'sha256':sha(b),'size':len(b),'dynamic_root':dyn[3],'dynamic_extent':dyn[5],'dynamic_rows':dynamic,'pltgot':mapped(plt[0]) if plt else None,'named_gots':got,'symtab_count':sum(r[1]==2 for r in rows),'section_count':sn}
r={f:inspect((a.out/f).read_bytes()) for f in ['original.elf','stripped.elf','no-section-header.elf']}
for case in r.values():
 assert case['dynamic_rows']==r['original.elf']['dynamic_rows']
 assert case['pltgot']==r['original.elf']['pltgot']
assert a.input.read_bytes()==s
(a.out/'controls.json').write_text(json.dumps({'input_sha256':sha(s),'strip_command':[str(a.strip.resolve()),'--strip-all'],'strip_exit':x.returncode,'cases':r,'scope':'ELF file interpretation only; no ELF target execution and no recovery of missing symbols or sections.'},indent=2)+'\n')
print(a.out/'controls.json')
