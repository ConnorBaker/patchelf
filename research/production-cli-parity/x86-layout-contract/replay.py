#!/usr/bin/env python3
"""Probe loader observations and the actual stripped split-LOAD precondition."""
from pathlib import Path
import argparse,hashlib,json,os,shutil,struct,subprocess
p=argparse.ArgumentParser(description=__doc__)
for n in ('candidate','reference','qemu','guest-sysroot','strip','fixtures','observer','output'):p.add_argument('--'+n,type=Path,required=True)
p.add_argument('--host-libs',type=Path)
a=p.parse_args()
for k,v in vars(a).items():
 if isinstance(v,Path):setattr(a,k,v.resolve())
a.output.mkdir(exist_ok=False);env={k:os.environ[k] for k in ('PATH','HOME') if k in os.environ};env['LC_ALL']='C'
if a.host_libs:env['LD_LIBRARY_PATH']=str(a.host_libs)
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def run(argv,timeout=30):
 r=subprocess.run([str(x) for x in argv],capture_output=True,env=env,timeout=timeout)
 return {'exit':r.returncode,'stdout':r.stdout.decode(errors='replace'),'stderr':r.stderr.decode(errors='replace')}
def headers(f):
 b=f.read_bytes();assert b[:6]==b'\x7fELF\x02\x01';off=struct.unpack_from('<Q',b,32)[0];sz,n=struct.unpack_from('<HH',b,54);hs=[struct.unpack_from('<II6Q',b,off+i*sz) for i in range(n)];loads=[h for h in hs if h[0]==1]
 return {'sha256':sha(f),'bytes':len(b),'phoff':off,'headers':hs,'load_biases':[h[3]-h[2] for h in loads]}
def guest(f):return run([a.qemu,'-L',a.guest_sysroot,'-E','LD_LIBRARY_PATH='+str(a.fixtures),f])
def observe(f):return dict(**headers(f),guest=guest(f))
def read(p):
 b=p.read_bytes();off=struct.unpack_from('<Q',b,32)[0];sz,n=struct.unpack_from('<HH',b,54);return b,struct.unpack_from('<Q',b,24)[0],off,sz,n,[struct.unpack_from('<II6Q',b,off+i*sz) for i in range(n)]
def check(source,p):
 old,_,_,_,_,oh=read(source);b,entry,off,sz,n,hs=read(p);ls=[h for h in hs if h[0]==1];span=sz*n;back=[h for h in ls if h[2]<=off and off+span<=h[2]+h[5]]
 def mapped(v,length):
  rs=[h for h in ls if h[3]<=v and v+length<=h[3]+h[5]]
  return [b[h[2]+v-h[3]:h[2]+v-h[3]+length] for h in rs]
 code=any(h[0]==1 and h[1]&1 for h in oh) and all(mapped(h[3],h[5]) and all(x==old[h[2]:h[2]+h[5]] for x in mapped(h[3],h[5])) for h in oh if h[0]==1 and h[1]&1)
 r={'file':p.name,'source':source.name,'entry_exec_backed':any(h[1]&1 and h[3]<=entry<h[3]+h[5] for h in ls),'pht_single_backing':len(back)==1,'pht_descriptor_matches_backing':len(back)==1 and sum(h[0]==6 for h in hs)==1 and all(h[3]==back[0][3]+off-back[0][2] and h[2]==off and h[5]==span for h in hs if h[0]==6),'load_bounds':all(h[2]+h[5]<=len(b) and h[5]<=h[6] for h in ls),'load_sorted':all(a[3]<=b[3] for a,b in zip(ls,ls[1:])),'page_congruent_4096':all((h[3]-h[2])%4096==0 for h in ls),'original_exec_bytes_at_same_va':code,'wx_load':any(h[1]&3==3 for h in ls)}
 assert all(v for k,v in r.items() if isinstance(v,bool) and k!='wx_load'),r
 return r

inputs={str(f):sha(f) for f in [a.observer,a.fixtures/'main-no-pie-rpath',a.fixtures/'main-no-pie']};writers={'C':a.reference,'L':a.candidate};obs=[]
for name,w in [('source',None),('C',a.reference),('L',a.candidate)]:
 f=a.output/('observer-'+name);shutil.copy2(a.observer,f);record={'writer':name}
 if w:
  record['edit']=run([w,'--set-rpath','0'*800,f]);assert record['edit']['exit']==0,record
 record['observed']=observe(f);assert record['observed']['guest']['exit']==0,record
 fields=dict(item.split('=',1) for item in record['observed']['guest']['stdout'].split())
 assert fields['dynamic_in_relro']==('0' if name=='C' else '1')
 assert fields['dynamic_writable']==('1' if name=='C' else '0')
 assert fields['text_writable']=='0' and fields['wx_load']=='0'
 obs.append(record)
page_growth=[]
for label,writer in writers.items():
 f=a.output/('page-growth-'+label);source=a.fixtures/'main-no-pie';shutil.copy2(source,f)
 before=observe(f);edit=run([writer,'--set-rpath','0'*800,f]);after=observe(f)
 assert edit['exit']==0 and after['guest']['exit']==46
 oldfirst=next(h[3] for h in before['headers'] if h[0]==1);newfirst=next(h[3] for h in after['headers'] if h[0]==1)
 page_growth.append({'writer':label,'before':before,'edit':edit,'after':after,'decrement':oldfirst-newfirst,'exact_upstream_coordinate_assertion':oldfirst-newfirst==4096})
rows=[]
for page,size in [(8192,1600),(65536,16000)]:
 for first,second in [('C','L'),('C','C'),('L','C'),('L','L')]:
  f=a.output/f'strip-{page}-{first}{second}';shutil.copy2(a.fixtures/'main-no-pie-rpath',f);row={'page':page,'first':first,'second':second,'source':observe(f)}
  for step,cmd in [('grow',[writers[first],'--page-size',page,'--set-rpath','0'*800,f]),('strip',[a.strip,f]),('regrow',[writers[second],'--set-rpath','0'*size,f])]:
   row[step]={'command':run(cmd),'observed':observe(f)};assert row[step]['command']['exit']==0,row
   assert row[step]['observed']['guest']['exit']==46,row
  if first=='C':assert len(set(row['strip']['observed']['load_biases'][:2]))==2,row
  rows.append(row)
for f,h in inputs.items():assert sha(Path(f))==h,f
fields=[check(a.fixtures/'main-no-pie',f) for f in a.output.glob('page-growth-*')]+[check(a.fixtures/'main-no-pie-rpath',f) for f in a.output.glob('strip-*')]+[check(a.observer,f) for f in a.output.glob('observer-*')]
receipt={'image_contract_fields':fields,'observer':obs,'page_growth':page_growth,'strip_cross':rows,'inputs':inputs,'tools':{k:{'sha256':sha(getattr(a,k))} for k in ('candidate','reference','qemu','strip')},'qemu_version':run([a.qemu,'--version']),'input_unchanged':True,'scope':'x86 Linux-user emulator with explicit glibc sysroot; no native-x86 or universal loader claim'}
(a.output/'result.json').write_text(json.dumps(receipt,indent=2)+'\n');print(a.output/'result.json')
