"""Interpreter-only stored append/fresh standalone removal comparison; no ELF execution."""
import argparse,concurrent.futures,hashlib,json,os,pathlib,struct,subprocess,time
p=argparse.ArgumentParser();p.add_argument('--imports',type=pathlib.Path,required=True);p.add_argument('--sdk',type=pathlib.Path,required=True);p.add_argument('--mathlib',type=pathlib.Path,required=True);p.add_argument('--sources',type=pathlib.Path,required=True);p.add_argument('--fixture',type=pathlib.Path,required=True);p.add_argument('--out',type=pathlib.Path,required=True);a=p.parse_args();a.out.mkdir(exist_ok=False,parents=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();raw=a.fixture.read_bytes();assert sha(a.fixture)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01';assert raw[4:6]==b'\x02\x01';null=64976;assert struct.unpack_from('<Q',raw,null)[0]==0
sources={'original':a.fixture};mutations=[]
for name,off,value in [('null-residual',null+8,0x123456789abcdef0),('null-tag',null,21)]:
 b=bytearray(raw);old=bytes(b[off:off+8]);struct.pack_into('<Q',b,off,value);q=a.out/(name+'.elf');q.write_bytes(b);sources[name]=q;mutations.append({'name':name,'source_sha256':sha(a.fixture),'mutant_sha256':sha(q),'offset':off,'before_hex':old.hex(),'after_hex':bytes(b[off:off+8]).hex(),'changed_positions':[i for i,(x,y) in enumerate(zip(raw,b)) if x!=y],'scope':'controlled byte ablation, no whole ABI/native validity claim'})
cases=[('libc','original','libc.so.6'),('suffix','original','so.6'),('empty','original',''),('null-residual','null-residual','libc.so.6'),('null-tag','null-tag','libc.so.6')];env=dict(os.environ,LEAN_PATH=str(a.imports))
for key in ['LD_PRELOAD','LD_AUDIT','LD_LIBRARY_PATH']:env.pop(key,None)
records=[]
def run_one(label,variant,args,src,outputs):
 driver=a.sources/('TracedStoredRemovalMain.lean' if variant=='traced' else 'StoredBaselineMain.lean');cmd=[str(a.sdk/'bin/lake'),'env','lean','-DmaxHeartbeats=200000','--run',str(driver),*args];before=sha(src);t=time.monotonic();r=subprocess.run(cmd,cwd=a.mathlib,env=env,capture_output=True,text=True,timeout=150);record={'label':label,'variant':variant,'command':cmd,'source_sha256':before,'source_sha256_after':sha(src),'driver_sha256':sha(driver),'seconds':time.monotonic()-t,'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr,'outputs':{q.name:sha(q) for q in outputs if q.exists()}};(a.out/(label+'-'+variant+'.json')).write_text(json.dumps(record,indent=2)+'\n');return record
jobs=[]
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
 for label,source,text in cases:
  for variant in ['baseline','traced']:
   middle=a.out/(label+'-'+variant+'-set.elf');removed=a.out/(label+'-'+variant+'-removed.elf');jobs.append(pool.submit(run_one,label,variant,['compose',str(sources[source]),text,str(middle),str(removed)],sources[source],[middle,removed]))
 for future in concurrent.futures.as_completed(jobs):
  r=future.result();records.append(r);print(json.dumps({'label':r['label'],'variant':r['variant'],'exit':r['exit'],'seconds':r['seconds']}),flush=True)
comparisons=[]
for label,source,text in cases:
 rows=[r for r in records if r['label']==label];accepted=all(r['exit']==0 for r in rows);comparison={'label':label,'input':str(sources[source]),'input_sha256':sha(sources[source]),'request':text,'both_accept':accepted}
 if accepted:
  comparison['set_bytes_equal']=(a.out/(label+'-baseline-set.elf')).read_bytes()==(a.out/(label+'-traced-set.elf')).read_bytes();comparison['removed_bytes_equal']=(a.out/(label+'-baseline-removed.elf')).read_bytes()==(a.out/(label+'-traced-removed.elf')).read_bytes()
 comparisons.append(comparison)
# Alter current target SHT roles; fresh removal must elect from these bytes, not a carried source watch.
target=a.out/'libc-traced-set.elf';b=target.read_bytes();shoff=struct.unpack_from('<Q',b,40)[0];shnum=struct.unpack_from('<H',b,60)[0];assert shnum==28;assert struct.unpack_from('<I',b,shoff+5*64+4)[0]==11
for name,off,fmt,value in [('foreign-linked-pool',shoff+5*64+40,'<I',27),('changed-symbol-owner',shoff+5*64+16,'<Q',struct.unpack_from('<Q',b,shoff+5*64+16)[0]+8)]:
 data=bytearray(b);width=struct.calcsize(fmt);old=data[off:off+width];struct.pack_into(fmt,data,off,value);q=a.out/(name+'.elf');q.write_bytes(data);mutations.append({'name':name,'source_sha256':sha(target),'mutant_sha256':sha(q),'offset':off,'before_hex':old.hex(),'after_hex':bytes(data[off:off+width]).hex(),'changed_positions':[i for i,(x,y) in enumerate(zip(b,data)) if x!=y],'scope':'intentional target-role interference, not claimed valid ABI source'})
 for variant in ['baseline','traced']:
  output=a.out/(name+'-'+variant+'-removed.elf');r=run_one(name,variant,['remove',str(q),str(output)],q,[output]);records.append(r);print(json.dumps({'label':name,'variant':variant,'exit':r['exit'],'stderr':r['stderr']}),flush=True)
report={'selection':'exact stored input, actual setter, independently re-elected standalone removal; interpreter only','sdk':str(a.sdk),'imports':str(a.imports),'cases':comparisons,'mutations':mutations,'records':records,'limitations':['No universal equality between old manual clear and new traced family is proved.','Trailing-only remover excludes leading and absent-path cases.','Finite typed useful evidence is IO-loaded execution plus source theorem, not closed kernel evaluation of file bytes.']};(a.out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(comparisons,indent=2))
