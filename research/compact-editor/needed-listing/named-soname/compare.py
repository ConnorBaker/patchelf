"""Read the public SONAME separately from the ELF link editor and loaded provider."""
import hashlib,json,os,struct,sys
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
parser=ArgumentParser(description=__doc__)
parser.add_argument('editor',type=Path)
parser.add_argument('output',type=Path)
for tool in ('upstream','previous','first','candidate'): parser.add_argument(tool,type=Path)
args=parser.parse_args()
sys.path.insert(0,str(args.editor.resolve()/'tests'))
import comparison as c
scratch=TemporaryDirectory(prefix='patchelf-so-case-')
w=Path(scratch.name)
c.libraries(w)
src=w/'original'; b=src.read_bytes(); sh,stride,rs=c.sections(b);dyn=next(r for r in rs if r[1]==6);st=rs[dyn[6]]
pool,ws,_=c.dynamic(b);old=b'libguest.so';named=b'libquery.so';new=b'libedited.so';assert len(old)==len(named)
idx=struct.unpack_from('<Q',b,ws[14][0])[0];dep=struct.unpack_from('<Q',b,ws[1][0])[0]
# The appended non-allocated view has only its own name and no runtime address.
header=list(st);header[2:4]=(0,0)
split=c.earlier_section(w/'split',b,header,pool.replace(old,named))
# A second split owner occupies a disjoint, mapped, zero-filled gap of the first PT_LOAD.
def allocated_pool():
 a=bytearray(b);names=rs[struct.unpack_from('<H',a,62)[0]];ph=struct.unpack_from('<Q',a,32)[0]
 size,mem=struct.unpack_from('<QQ',a,ph+32);assert size==mem and struct.unpack_from('<I',a,ph)[0]==1
 off=(size+7)&~7;end=off+len(pool);assert not any(a[size:end])
 a[off:end]=pool.replace(old,named);struct.pack_into('<QQ',a,ph+32,end,end)
 tab=bytearray(a[sh:sh+stride*len(rs)]);struct.pack_into('<I',tab,dyn[6]*stride,names[5])
 labels=a[names[4]:names[4]+names[5]]+b'linked-dynamic-strings\0'
 struct.pack_into('<QQ',tab,struct.unpack_from('<H',a,62)[0]*stride+24,len(a),len(labels))
 a.extend(labels);a.extend(bytes(-len(a)%8));entry=list(st);entry[3:6]=(off,off,len(pool))
 tab.extend(struct.pack('<IIQQQQIIQQ',*entry));struct.pack_into('<Q',a,40,len(a));struct.pack_into('<H',a,60,len(rs)+1)
 target=w/'allocated-split';target.write_bytes(a+tab);return target
allocated=allocated_pool()
# Probe glibc's own notion of resident SONAME. Neither basename has an installed file.
def resident(file,name):
 script='''import ctypes as c,sys
s=c.CDLL(sys.argv[1])
try: p=c.CDLL(sys.argv[2])
except OSError: print("missing")
else: print(p.observe())
'''
 return c.run([sys.executable,'-c',script,file,os.fsdecode(name)],cwd=w).stdout.strip()
assert resident(split,old)=='17' and resident(split,named)=='missing'
# Independently ask GNU ld which dependency it records and run it without a search-file alias.
client=w/'client.so'
c.library(client,'extern int observe(void); int call(void){return observe();}',str(split))
linkpool,linkwords,_=c.dynamic(client.read_bytes());n=struct.unpack_from('<Q',client.read_bytes(),linkwords[1][0])[0]
linked=linkpool[n:linkpool.index(0,n)];assert linked==old,linked
print('static client needs',os.fsdecode(linked),'resident',resident(split,linked),'named',resident(split,named))
def importer(provider):
 return c.run([sys.executable,'-c',"""import ctypes as c,sys
provider=c.CDLL(sys.argv[1])
try: importer=c.CDLL(sys.argv[2])
except OSError as e:
 assert str(e).startswith("libguest.so:"), str(e)
 print("missing")
else: print(importer.call())
""",provider,client],cwd=w).stdout.strip()
assert importer(split)==importer(allocated)=="17"
def table(fname,words,tail=b'',kind=1):
 h=list(dyn);h[1:4]=(kind,0,0);return c.earlier_section(w/fname,b,h,b''.join(struct.pack('<QQ',*r) for r in words)+tail)
def mutated(name,data):
 p=w/name;p.write_bytes(data);return p
missing=bytearray(b);struct.pack_into('<I',missing,sh+dyn[6]*stride,0)
bad=len(pool);actual=bytearray(b);pos=next(i for i in range(dyn[4],dyn[4]+dyn[5],16) if struct.unpack_from('<Q',b,i)[0]==0)
assert not any(b[pos:pos+32]);struct.pack_into('<Q',actual,ws[14][0],bad);struct.pack_into('<QQ',actual,pos,14,idx)
stale=mutated('real-earlier-stale',actual)
assert resident(stale,old)=='17'
et=bytearray(missing);struct.pack_into('<H',et,16,2)
fixtures=[src,split,allocated,stale,mutated('missing',missing),mutated('ignored-ET_EXEC',et),
 table('last-and-tail',[(14,idx),(1,bad),(15,bad),(14,dep)],b'partial!'),
 table('early-invalid',[(14,bad),(14,idx),(0,0)]),table('end-empty',[(14,idx),(14,0)]),
 table('missing-tag',[(1,bad),(0,0),(14,bad)]),table('nobits',[(14,idx),(0,0)],kind=8)]
out=w/'out'
cases={'query':['--print-soname'],'phases':['--print-os-abi','--print-soname','--print-needed'],'set':['--set-soname',os.fsdecode(new)],'query-set':['--print-soname','--set-soname',os.fsdecode(new)],'cache':['--build-resolution-cache']}
def observe(tool,flags,source):
 out.write_bytes(b'prior');res=c.run([tool,*flags,'--output',out,source],ok=False,text=False)
 data=out.read_bytes();ret=[res.returncode,res.stdout.decode().replace(str(w),'<pkg>'),res.stderr.decode().replace(str(w),'<pkg>'),'unchanged' if data==source.read_bytes() else 'preserved' if data==b'prior' else 'changed']
 if data!=b'prior' and (source in [src,split,allocated,stale]):
  ret.append([resident(out,old),resident(out,named),resident(out,new),importer(out)])
 if flags==['--build-resolution-cache'] and ret[3]=='changed' and source in [src,stale,allocated]:
  # Parse all aligned records in the actual published PT_NOTEs and elect the named section independently.
  nrow=c.sections(data)[2];lab=nrow[struct.unpack_from('<H',data,62)[0]];lab=data[lab[4]:lab[4]+lab[5]]
  name=lambda entry: lab[entry[0]:lab.index(0,entry[0])]
  row=next(s for s in nrow if name(s)==b'.note.nixos.ldcache')
  need=b'libfirst.so\0='+os.fsencode(w/'old/libfirst.so')+b'\0\0'
  record=struct.pack('<III6s2x',6,len(need),0x63a86cb6,b'NixOS\0')+need
  record+=bytes(-len(record)%4)
  assert data[row[4]:row[4]+row[5]]==record
  ph=struct.unpack_from('<Q',data,32)[0];sz,cnt=struct.unpack_from('<HH',data,54)
  segments=[struct.unpack_from('<IIQQQQQQ',data,ph+i*sz) for i in range(cnt)]
  assert any(z[0]==4 and data[z[2]:z[2]+z[5]].count(record)==1 for z in segments)
  ret+=['named and PT_NOTE descriptor selects old/libfirst.so']
 ret.append(hashlib.sha256(data).hexdigest())
 return ret
tools={tool:getattr(args,tool).resolve() for tool in ('upstream','previous','first','candidate')}
results={k:{f.name:{key:observe(t,flags,f) for key,flags in cases.items()} for f in fixtures} for k,t in tools.items()}
assert results['upstream']['allocated-split']['query'][4] == ['17','missing','missing','17']
assert results['upstream']['allocated-split']['cache'][4] == ['missing','17','missing','missing']
assert results['candidate']['real-earlier-stale']['cache'][4] == ['17','missing','missing','17']
assert all(results['candidate'][f.name]['query']==results['upstream'][f.name]['query'] for f in fixtures)
identity={}
for k,t in tools.items():
 identity[k]={}
 for target in [old,named]:
  for retain in [False,True]:
   f=w/'in-place.so';f.write_bytes(allocated.read_bytes());os.utime(f,ns=(10**9,10**9))
   flags=['--no-clobber-old-sections'] if retain else []
   res=c.run([t,'--print-soname',*flags,'--set-soname',os.fsdecode(target),f],ok=False)
   identity[k][os.fsdecode(target)+str(retain)]=[res.returncode,res.stdout,res.stderr,
     f.read_bytes()==allocated.read_bytes(),f.stat().st_mtime_ns==10**9,importer(f),c.run([tools['upstream'],'--print-soname',f]).stdout]
assert results['first']==results['candidate'] and identity['first']==identity['candidate']
args.output.write_text(json.dumps({'native_sha256':{k:hashlib.sha256(t.read_bytes()).hexdigest() for k,t in tools.items()},
  'in_place_identity':identity,'outcomes':results},indent=2)+'\n')
scratch.cleanup()
