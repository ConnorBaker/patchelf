"""Run literal source admission and the theorem-consuming CLI; no native or ABI claims for mutations."""
from pathlib import Path
import argparse,hashlib,json,os,struct,subprocess,time
p=argparse.ArgumentParser();p.add_argument('--lake',required=True,type=Path);p.add_argument('--mathlib',required=True,type=Path);p.add_argument('--imports',required=True,type=Path);p.add_argument('--out',required=True,type=Path);a=p.parse_args();base=Path(__file__).resolve().parents[1];out=a.out.resolve();out.mkdir(exist_ok=False);fixtures=out/'fixtures';fixtures.mkdir();sha=lambda b:hashlib.sha256(b).hexdigest()
b=(base/'fixtures/apt.elf').read_bytes();assert sha(b)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01';phoff=struct.unpack_from('<Q',b,32)[0];ent,num=struct.unpack_from('<HH',b,54);ps=[struct.unpack_from('<IIQQQQQQ',b,phoff+i*ent)for i in range(num)];di=next(i for i,x in enumerate(ps)if x[0]==2);dynamic=ps[di]
active=[]
for at in range(dynamic[2],dynamic[2]+dynamic[5],16):
 row=struct.unpack_from('<QQ',b,at)
 if row[0]==0:stop=at;break
 active.append((at,row))
else:raise AssertionError('no source NULL')
need=next(at for at,row in active if row[0]==1);debug=next(at for at,row in active if row[0]==21)
cases=[('ordinary',b,'$ORIGIN/lib',True)]
for name,index in [('retained-empty',1691),('equal-nul-policy',1702)]:
 c=bytearray(b);struct.pack_into('<Q',c,need+8,index);cases.append((name,bytes(c),'$ORIGIN/lib',False))
c=bytearray(b);c[2016+1691]=65;cases.append(('occupied-tail',bytes(c),'$ORIGIN/lib',False))
c=bytearray(b);struct.pack_into('<Q',c,phoff+di*ent+32,32*16);struct.pack_into('<Q',c,phoff+di*ent+40,32*16);cases.append(('no-spare',bytes(c),'$ORIGIN/lib',False))
c=bytearray(b);struct.pack_into('<Q',c,stop,29);cases.append(('existing-path',bytes(c),'$ORIGIN/lib',False))
c=bytearray(b);struct.pack_into('<Q',c,debug+8,1691);cases.append(('retained-numeric',bytes(c),'$ORIGIN/lib',True))
cases.extend([('some-empty',b,'',True),('too-long',b,'x'*2048,False)])
records=[];env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','TMPDIR','LANG','LC_ALL','ELAN_HOME'}};env['LEAN_PATH']=str(a.imports.resolve())
for name,data,text,accepted in cases:
 d=out/name;d.mkdir();src=fixtures/(name+'.elf');src.write_bytes(data);target=d/'output.elf';runs=[]
 for main,args in [('NewTextResourcesMain',[str(src),text]),('CertifiedNewTextMain',[str(src),str(target),text])]:
  source=base/'primary/sources'/(main+'.lean');cmd=[str(a.lake.resolve()),'env','lean','--run',str(source),*args];start=time.monotonic();r=subprocess.run(cmd,cwd=a.mathlib.resolve(),env=env,capture_output=True,text=True,timeout=90);runs.append({'command':cmd,'cwd':str(a.mathlib.resolve()),'LEAN_PATH':env['LEAN_PATH'],'source_sha256':sha(source.read_bytes()),'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr,'seconds':time.monotonic()-start})
 assert(runs[1]['exit']==0)==accepted,(name,runs)
 assert('resources=true'in runs[0]['stdout'])==accepted,(name,runs)
 if name=='ordinary':assert sha(target.read_bytes())=='a08d891d9f421b443a55a17d67090169c56a760787b10c40d98a919b69e50886'
 records.append({'name':name,'source_sha256':sha(data),'request_hex':text.encode().hex(),'expected_accept':accepted,'runs':runs,'output_sha256':sha(target.read_bytes())if target.exists()else None})
report={'status':'pass','scope':'Source eligibility and actual certified runtime construction. Mutations are decoder/profile controls, not native/ABI-validity claims. Equal-NUL rejection is conservative policy. Some-empty is present path, not command no-op.','records':records};(out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(out/'report.json')
