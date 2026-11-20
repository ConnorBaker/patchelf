"""Native i386 NEEDED/implicit-addend overlap control, reusing existing linked images."""
from pathlib import Path
import os,struct,subprocess,json,hashlib,shutil
import argparse
p=argparse.ArgumentParser(description=__doc__)
for k in ('templates','as','ld','host-libs','qemu','guest','lean','upstream','out'):p.add_argument('--'+k,type=Path,required=True)
a=vars(p.parse_args());w=a['out'].resolve();w.mkdir(parents=True,exist_ok=False);(w/'xx').mkdir();(w/'provider.s').write_text('.text\n.global provider_seen\nprovider_seen: ret\n.section .note.GNU-stack,"",@progbits\n');env={k:os.environ[k] for k in ('HOME','PATH','TMPDIR') if k in os.environ};records=[]
tools={n:{'path':str(a[n].resolve()),'sha256':hashlib.sha256(a[n].read_bytes()).hexdigest()} for n in ('as','ld','qemu','lean','upstream')}
assert tools['upstream']['sha256']=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
(w/'tool-pins.json').write_text(json.dumps(tools,indent=2)+'\n')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def run(label,args,native=False,tool=False):
 e=dict(env)
 if tool:e['LD_LIBRARY_PATH']=str(a['host_libs'].resolve())
 q=subprocess.run(args,cwd=w,env=e,capture_output=True,timeout=20);(w/(label+'.stdout')).write_bytes(q.stdout);(w/(label+'.stderr')).write_bytes(q.stderr);r={'label':label,'argv_hex':[os.fsencode(x).hex() for x in args],'exit':q.returncode,'stdout_hex':q.stdout.hex(),'stderr_hex':q.stderr.hex(),'native_guest':native};records.append(r);(w/'commands.json').write_text(json.dumps(records,indent=2)+'\n');return q
assert run('provider-as',[tools['as']['path'],'-o',str(w/'provider.o'),str(w/'provider.s')],tool=True).returncode==0
assert run('provider-ld',[tools['ld']['path'],'-shared','--build-id=none','--soname','same-provider.so','-o',str(w/'provider.so'),str(w/'provider.o')],tool=True).returncode==0
for name in ['aaa','bbb']:(w/'xx'/name).symlink_to('../provider.so')
assert os.stat(w/'xx/aaa').st_ino==os.stat(w/'xx/bbb').st_ino
def view(b):
 assert b[:6]==b'\x7fELF\x01\x01';ph=struct.unpack_from('<I',b,28)[0];size,n=struct.unpack_from('<HH',b,42);ps=[struct.unpack_from('<8I',b,ph+i*size) for i in range(n)];dyn,=[p for p in ps if p[0]==2];tags={}
 for pos in range(dyn[1],dyn[1]+dyn[4],8):
  tag,val=struct.unpack_from('<II',b,pos)
  if tag==0:break
  assert tag not in tags;tags[tag]=(pos,val)
 def mapped(va,width):
  off,=[p[1]+va-p[2] for p in ps if p[0]==1 and p[2]<=va and va+width<=p[2]+p[4]];return off
 rel=mapped(tags[17][1],8);site,kind=struct.unpack_from('<II',b,rel);assert kind==8;addend=struct.unpack_from('<I',b,mapped(site,4))[0];pool=mapped(tags[5][1],tags[10][1]);code=tags.get(1,tags.get(29))[1];text=bytes(b[pool+code:]).split(b'\0',1)[0]
 sh=struct.unpack_from('<I',b,32)[0];ents,count=struct.unpack_from('<HH',b,46);ss=[struct.unpack_from('<10I',b,sh+i*ents) for i in range(count)];sht,=[s for s in ss if s[1]==6 and s[3]==dyn[2] and s[4]==dyn[1]];linked=ss[sht[6]];assert linked[1]==3
 return {'dynamic_offset':dyn[1],'dynamic_size':dyn[4],'needed_value_offset':tags.get(1,tags.get(29))[0]+4,'pool_offset':pool,'pool_size':tags[10][1],'name_index':code,'name_hex':text.hex(),'REL_va':tags[17][1],'REL_file':rel,'REL_row_hex':bytes(b[rel:rel+8]).hex(),'site_va':site,'site_file':mapped(site,4),'addend':addend,'section_dynamic_link':sht[6],'section_dynamic_size':sht[5],'linked_pool_offset':linked[4],'linked_pool_size':linked[5]}
def guest(label,path):return run(label,[tools['qemu']['path'],'-L',str(a['guest'].resolve()),str(path)],native=True).returncode
results=[]
for name in ['base-alias','base-disjoint','spare-alias']:
 old=a['templates']/name;b=bytearray(old.read_bytes());v=view(b);assert b[v['needed_value_offset']-4:v['needed_value_offset']]==struct.pack('<I',29);struct.pack_into('<I',b,v['needed_value_offset']-4,1);src=w/(name+'.source');src.write_bytes(b);src.chmod(0o755);v=view(b);assert bytes.fromhex(v['name_hex'])==b'xx/aaa';status=guest(name+'-source-native',src);assert status==35,(name,status)
 r={'case':name,'source':str(src),'source_sha256':sha(src),'source_native':status,'source_view':v,'outputs':{}}
 for writer in ['lean','upstream']:
  out=w/(name+'.'+writer);q=run(name+'-'+writer,[os.fsencode(tools[writer]['path']),b'--replace-needed',b'xx/aaa',b'xx/bbb',b'--output',os.fsencode(out),os.fsencode(src)]);d={'exit':q.returncode,'output_exists':out.exists()}
  if out.exists():d.update(sha256=sha(out),view=view(out.read_bytes()),native=guest(name+'-'+writer+'-native',out))
  r['outputs'][writer]=d
 assert sha(src)==r['source_sha256'];results.append(r);(w/'results.json').write_text(json.dumps({'provider_sha256':sha(w/'provider.so'),'provider_aliases_same_inode':True,'cases':results},indent=2)+'\n');print(json.dumps(r),flush=True)

# Constructive diagnostic over the SAME real upstream pool-extension bytes.
source=w/'base-alias.source';bad=w/'base-alias.upstream';old=source.read_bytes();buf=bytearray(bad.read_bytes());before=view(old);after=view(buf)
assert before['REL_row_hex']==after['REL_row_hex'] and before['REL_va']==after['REL_va'] and before['site_va']==after['site_va']
assert before['addend']==0x616161 and after['addend']==0x5a5a5a5a
buf[after['site_file']:after['site_file']+4]=old[before['site_file']:before['site_file']+4]
safe=w/'pool-extension-retained';safe.write_bytes(buf);safe.chmod(0o755);safeview=view(buf)
assert safeview['name_hex']==b'xx/bbb'.hex() and safeview['addend']==before['addend']
status=guest('pool-extension-retained-native',safe);assert status==35
(w/'constructive.json').write_text(json.dumps(dict(source_sha256=sha(source),upstream_sha256=sha(bad),retained_sha256=sha(safe),native_exit=status,restored_span=[after['site_file'],4]),indent=2)+'\n')
compound=[];source=w/'spare-alias.source'
for order in ['needed-path','path-needed']:
 out=w/('compound-'+order);needed=[b'--replace-needed',b'xx/aaa',b'xx/bbb'];path=[b'--set-rpath',b'xx/ccc'];flags=needed+path if order=='needed-path' else path+needed
 q=run('compound-'+order,[os.fsencode(tools['lean']['path']),*flags,b'--output',os.fsencode(out),os.fsencode(source)])
 r=dict(order=order,exit=q.returncode,stderr_hex=q.stderr.hex(),output_exists=out.exists())
 if out.exists():r.update(output_sha256=sha(out),view=view(out.read_bytes()),native=guest('compound-'+order+'-native',out))
 compound.append(r)
(w/'compound.json').write_text(json.dumps(compound,indent=2)+'\n')
assert all(d['native']==35 for r in results for name,d in r['outputs'].items() if name=='lean' and d['output_exists'])
