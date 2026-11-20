from pathlib import Path
import argparse,subprocess,struct,json,hashlib,os
p=argparse.ArgumentParser()
for n in ('candidate','reference','out'):p.add_argument('--'+n,type=Path,required=True)
a=p.parse_args();a.out=a.out.resolve();a.out.mkdir(exist_ok=False);a.candidate=a.candidate.resolve();a.reference=a.reference.resolve()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def cmd(xs):
 r=subprocess.run(list(map(str,xs)),cwd=a.out,capture_output=True,timeout=60)
 return {'argv':[str(x) for x in xs],'exit':r.returncode,'stdout':r.stdout.decode(errors='replace'),'stderr':r.stderr.decode(errors='replace')}
def inspect(p):
 b=p.read_bytes();assert b[:6]==b'\x7fELF\x02\x01';o=struct.unpack_from('<Q',b,40)[0];ss,nn,ni=struct.unpack_from('<HHH',b,58);secs=[struct.unpack_from('<IIQQQQIIQQ',b,o+i*ss) for i in range(nn)];sym=next(r for r in secs if r[1]==11);pool=secs[sym[6]];strings=b[pool[4]:pool[4]+pool[5]]
 def cstr(i):assert 0<=i<len(strings);return strings[i:strings.index(0,i)].decode()
 syms=[struct.unpack_from('<IBBHQQ',b,i) for i in range(sym[4],sym[4]+sym[5],sym[9])];vs=next((r for r in secs if r[1]==0x6fffffff),None);versions=list(struct.unpack_from('<'+'H'*len(syms),b,vs[4])) if vs else [0]*len(syms)
 names_header=secs[ni];section_names=b[names_header[4]:names_header[4]+names_header[5]]
 def section_name(i):
  if i==0:return 'UND'
  if i>=0xff00:return 'SPECIAL:'+str(i)
  x=secs[i][0];return section_names[x:section_names.index(0,x)].decode()
 rows=[{'section_name':section_name(r[3]),'name':cstr(r[0]),'info':r[1],'other':r[2],'section':r[3],'value':r[4],'size':r[5],'version':v} for r,v in zip(syms,versions)]
 # Version definitions resolve raw indices to identities, independently of .gnu.version order.
 vd=next((r for r in secs if r[1]==0x6ffffffd),None);defs={};pos=vd[4] if vd else 0
 while pos:
  _,_,idx,_,_,aux,nxt=struct.unpack_from('<HHHHIII',b,pos);name,_=struct.unpack_from('<II',b,pos+aux);defs[idx]=cstr(name)
  if not nxt:break
  pos+=nxt
 for r in rows:r['version_name']=defs.get(r['version']&0x7fff,'')
 def sysv(name,t):
  h=0
  for c in name.encode():
   h=(h<<4)+c;high=h&0xf0000000;h=(h^(high>>24))&~high
  nb,nc=struct.unpack_from('<II',b,t[4]);buckets=struct.unpack_from('<'+'I'*nb,b,t[4]+8);chains=struct.unpack_from('<'+'I'*nc,b,t[4]+8+4*nb);i=buckets[h%nb];seen=set();found=[]
  while i:
   assert i<nc and i not in seen;seen.add(i)
   if rows[i]['name']==name:found.append(i)
   i=chains[i]
  return found
 def gnu(name,t):
  h=5381
  for c in name.encode():h=(h*33+c)&0xffffffff
  nb,start,nw,shift=struct.unpack_from('<IIII',b,t[4]);word=struct.unpack_from('<Q',b,t[4]+16+8*((h//64)%nw))[0];mask=(1<<(h%64))|(1<<((h>>shift)%64))
  if word&mask!=mask:return []
  bp=t[4]+16+8*nw;i=struct.unpack_from('<I',b,bp+4*(h%nb))[0];found=[]
  if i<start:return []
  while True:
   ch=struct.unpack_from('<I',b,bp+4*nb+4*(i-start))[0]
   if (ch|1)==(h|1) and rows[i]['name']==name:found.append(i)
   if ch&1:break
   i+=1;assert i<len(rows)
  return found
 hashes={}
 for typ,label,lookup in [(5,'sysv',sysv),(0x6ffffff6,'gnu',gnu)]:
  t=next((r for r in secs if r[1]==typ),None)
  if t:
   hashes[label]={}
   for name in sorted({r['name'] for r in rows if r['section'] and r['info']>>4 in [1,2]}):
    want=[i for i,r in enumerate(rows) if r['name']==name and r['section'] and r['info']>>4 in [1,2]];got=lookup(name,t);assert set(want)<=set(got),(p,name,label,want,got);hashes[label][name]=got
 relocations=[]
 for sec in secs:
  if sec[1] not in [4,9] or secs[sec[6]][1]!=11:continue
  for pos in range(sec[4],sec[4]+sec[5],sec[9]):
   off,info=struct.unpack_from('<QQ',b,pos);add=struct.unpack_from('<q',b,pos+16)[0] if sec[1]==4 else None
   relocations.append({'offset':off,'type':info&0xffffffff,'addend':add,'symbol':rows[info>>32]})
 return {'sha256':sha(p),'symbols':rows,'hash_queries':hashes,'relocations':relocations}
(a.out/'exports.c').write_text('''int north(void){return 37;}\nint south(void){return 91;}\nint from_north(void){return north();}\nextern __typeof(north) alias_north __attribute__((alias("north")));\n''')
(a.out/'versions.map').write_text('V_N { global: north; alias_north; from_north; local: *; };\nV_S { global: south; } V_N;\n')
(a.out/'duplicate.c').write_text('''int old_body(void){return 17;}\nint new_body(void){return 29;}\n__asm__(".symver old_body,north@V_1");\n__asm__(".symver new_body,north@@V_2");\n''');(a.out/'duplicate.map').write_text('V_1 {}; V_2 {} V_1;\n')
load=r'''import ctypes,json,sys
x=ctypes.CDLL(sys.argv[1],mode=os.RTLD_NOW) if False else ctypes.CDLL(sys.argv[1],mode=2)
lib=ctypes.CDLL(None);lib.dlvsym.argtypes=[ctypes.c_void_p,ctypes.c_char_p,ctypes.c_char_p];lib.dlvsym.restype=ctypes.c_void_p
actual=[]
for name,version,value in json.loads(sys.argv[2]):
 ptr=lib.dlvsym(x._handle,name.encode(),version.encode());assert ptr,(name,version)
 result=ctypes.CFUNCTYPE(ctypes.c_int)(ptr)();assert result==value,(name,version,result,value);actual.append([name,version,result])
print(json.dumps(actual))
''';(a.out/'lookup.py').write_text(load)
records=[]
for style in ('sysv','gnu','both'):
 for fixture in ('exports','duplicate'):
  f=a.out/(fixture+'-'+style+'.so');build=cmd(['cc','-fPIC','-shared','-Wl,--hash-style='+style,'-Wl,--version-script='+('versions.map' if fixture=='exports' else 'duplicate.map'),fixture+'.c','-o',f]);assert build['exit']==0,build
  before=inspect(f)
  cases={'chain':[('north','south'),('south','other'),('alias_north','alias_new')],'swap':[('north','south'),('south','north')],'merge':[('north','common'),('south','common')]} if fixture=='exports' else {'versions':[('north','renamed')]}
  for case,pairs in cases.items():
   mp=a.out/(fixture+'-'+style+'-'+case+'.map');mp.write_text(''.join(x+' '+y+'\n' for x,y in pairs));mapping=dict(pairs)
   expected=[('north','V_N',37),('south','V_S',91),('alias_north','V_N',37),('from_north','V_N',37)] if fixture=='exports' else [('north','V_1',17),('north','V_2',29)]
   for writer,exe in [('C',a.reference),('Lean',a.candidate)]:
    target=a.out/(fixture+'-'+style+'-'+case+'-'+writer+'.so');edit=cmd([exe,'--rename-dynamic-symbols',mp,'--output',target,f]);assert edit['exit']==0,edit;after=inspect(target)
    # Compare names modulo the single requested substitution, preserving values and versions.
    key=lambda r:(r['name'],r['info'],r['other'],r['section_name'],r['value'],r['size'],r['version_name'],r['version']&0x8000)
    wanted=sorted(key(dict(r,name=mapping.get(r['name'],r['name']))) for r in before['symbols']);got=sorted(key(r) for r in after['symbols']);assert wanted==got,(style,fixture,case,writer,wanted,got)
    assert [(x['offset'],x['type'],x['addend'],key(dict(x['symbol'],name=mapping.get(x['symbol']['name'],x['symbol']['name'])))) for x in before['relocations']]==[(x['offset'],x['type'],x['addend'],key(x['symbol'])) for x in after['relocations']],(style,case,writer,'relocation identity')
    calls=[(mapping.get(n,n),v,z) for n,v,z in expected];native=cmd(['python3',a.out/'lookup.py',target,json.dumps(calls)]);assert native['exit']==0,native
    records.append({'style':style,'fixture':fixture,'case':case,'writer':writer,'edit':edit,'before':before,'after':after,'native':native})
  assert sha(f)==before['sha256']
 # Duplicate source map: both parsers reject without output.
 f=a.out/('exports-'+style+'.so');mp=a.out/'duplicate-source.map';mp.write_text('north alpha\nnorth beta\n')
 for writer,exe in [('C',a.reference),('Lean',a.candidate)]:
  target=a.out/('duplicate-source-'+style+'-'+writer);target.write_bytes(b'sentinel');edit=cmd([exe,'--rename-dynamic-symbols',mp,'--output',target,f]);assert edit['exit']!=0 and target.read_bytes()==b'sentinel',edit
  records.append({'style':style,'case':'duplicate-source','writer':writer,'edit':edit,'sentinel_preserved':True})
result={'candidate_sha256':sha(a.candidate),'reference_sha256':sha(a.reference),'native_arch':cmd(['uname','-m']),'compiler':cmd(['cc','--version']),'cases':records,'scope':'Native fixture tests and independent direct hash traversal; no universal rename/loader theorem'};(a.out/'results.json').write_text(json.dumps(result,indent=2)+'\n');print(len(records),'native rename cases PASS',a.out/'results.json')
