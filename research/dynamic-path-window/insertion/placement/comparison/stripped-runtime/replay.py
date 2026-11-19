#!/usr/bin/env python3
"""Fixed real stripped AArch64 input: PT-only roles, temporary RUNPATH edit, native controls."""
import argparse,hashlib,json,os,pathlib,platform,shutil,struct,subprocess,tempfile
SOURCE='a82c1b5fd392d72148d53992a860224ff3753cb2dc8909e9bdd1620e54ee1b88'
TOOL='025b242ae50cf413cc510885188f7ea2c6bd814891b72fd4708bb7d2a2b91b57'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def observe(path):
 b=path.read_bytes();assert b[:6]==b'\x7fELF\x02\x01' and struct.unpack_from('<H',b,18)[0]==183
 phoff=struct.unpack_from('<Q',b,32)[0];stride,n=struct.unpack_from('<HH',b,54);assert stride==56
 rows=[dict(zip(('kind','flags','offset','address','physical','filesz','memsz','align'),struct.unpack_from('<IIQQQQQQ',b,phoff+i*56)),index=i)for i in range(n)]
 loads=[r for r in rows if r['kind']==1]
 def mapped(va,size):
  found=[(r['index'],r['offset']+va-r['address'])for r in loads if r['address']<=va and va+size<=r['address']+r['filesz']]
  assert len(found)==1,(va,size,found)
  idx,off=found[0];assert off+size<=len(b);return {'load_index':idx,'offset':off}
 ds=[r for r in rows if r['kind']==2];assert len(ds)==1;d=ds[0];dm=mapped(d['address'],d['filesz']);assert dm['offset']==d['offset']
 dynamic=[]
 for off in range(d['offset'],d['offset']+d['filesz'],16):
  tag,val=struct.unpack_from('<QQ',b,off);dynamic.append([tag,val])
  if tag==0:break
 assert dynamic[-1][0]==0
 def only(tag):
  vs=[v for t,v in dynamic if t==tag];assert len(vs)==1,(tag,vs);return vs[0]
 got=only(3);gm=mapped(got,24);words=list(struct.unpack_from('<QQQ',b,gm['offset']))
 strva=only(5);strsz=only(10);sm=mapped(strva,strsz)
 def text(i):
  assert i<strsz;end=b.index(0,sm['offset']+i,sm['offset']+strsz);return b[sm['offset']+i:end].decode()
 relro=[r for r in rows if r['kind']==0x6474e552]
 result={'sha256':sha(path),'bytes':len(b),'elf_type':struct.unpack_from('<H',b,16)[0],'machine':183,'programs':rows,'PT_DYNAMIC':d,'dynamic_mapping':dm,'dynamic_through_first_NULL':dynamic,'DT_PLTGOT':got,'got_mapping':gm,'got_first_three_file_words':words,'got0_equals_PT_DYNAMIC_address':words[0]==d['address'],'got_first24_in_RELRO':any(r['address']<=got and got+24<=r['address']+r['memsz']for r in relro),'needed':[text(v)for t,v in dynamic if t==1],'paths':[[t,text(v)]for t,v in dynamic if t in(15,29)]}
 # SHT used only after all runtime-role results above have been computed.
 shoff=struct.unpack_from('<Q',b,40)[0];ss,sn,si=struct.unpack_from('<HHH',b,58);assert ss==64 and si<sn
 sections=[struct.unpack_from('<IIQQQQIIQQ',b,shoff+i*64)for i in range(sn)];names=sections[si];ns=b[names[4]:names[4]+names[5]]
 named=[(ns[r[0]:ns.index(0,r[0])].decode(),r)for r in sections]
 result['section_cross_check']={'SHT_SYMTAB_count':sum(r[1]==2 for r in sections),'SHT_DYNSYM_count':sum(r[1]==11 for r in sections),'dynamic':[[name,r[3],r[4],r[5]]for name,r in named if r[1]==6],'got':[[name,r[3],r[4],r[5]]for name,r in named if name=='.got']}
 return result
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input',type=pathlib.Path,default=pathlib.Path('/usr/bin/true'));p.add_argument('--tool',required=True,type=pathlib.Path);p.add_argument('--out',required=True,type=pathlib.Path);p.add_argument('--native',action='store_true',help='Execute ONLY hash-pinned true copies before/after a harmless RUNPATH edit')
a=p.parse_args();a.input=a.input.resolve();a.tool=a.tool.resolve();a.out=a.out.resolve();assert sha(a.input)==SOURCE and sha(a.tool)==TOOL
a.out.mkdir(parents=True,exist_ok=False);env={'PATH':'/usr/bin:/bin','LANG':'C','LC_ALL':'C'}
def run(cmd):
 r=subprocess.run([str(x)for x in cmd],env=env,cwd=a.out,capture_output=True,text=True,timeout=15);return {'command':[str(x)for x in cmd],'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr}
original=a.out/'original-true';edited=a.out/'edited-true';shutil.copyfile(a.input,original);shutil.copyfile(a.input,edited);original.chmod(0o700);edited.chmod(0o700)
empty=a.out/'empty-library-directory';empty.mkdir();request=str(empty)
report={'source_pin':SOURCE,'tool_pin':TOOL,'tool_source_commit':'ce64dc3b741ade614bc5037676c8dd1ff705bb61','host_machine':platform.machine(),'request':{'operation':'set-rpath','value':request,'expected_tag':'DT_RUNPATH29'},'source':observe(original),'edit':run([a.tool,'--set-rpath',request,edited])};assert report['edit']['exit']==0
report['target']=observe(edited);assert report['target']['paths']==[[29,request]];assert report['source']['needed']==report['target']['needed'];assert report['target']['section_cross_check']['SHT_SYMTAB_count']==0
report['native']=[]
if a.native:
 assert platform.machine()=='aarch64'
 for args in [[],['--version']]:
  before=run([original]+args);after=run([edited]+args);assert before['exit']==after['exit']==0 and before['stdout']==after['stdout'] and before['stderr']==after['stderr']==''
  report['native'].append({'args':args,'before':before,'after':after,'equal':True})
assert not list(empty.iterdir());assert sha(a.input)==SOURCE and sha(original)==SOURCE
report['original_unchanged']=True;report['limits']='One fixed known benign true input and request. Finite native tests, not universal ABI/loader proof or Lean useful admission. Runtime role observations are Python byte decoding; SHT is cross-check only. No GOT[0]=_DYNAMIC premise.'
(a.out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(a.out/'report.json')
