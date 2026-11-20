from pathlib import Path
import hashlib,json,struct,subprocess,sys
src,out=map(Path,sys.argv[1:])
def load(p,provider=False):
 code='import ctypes,sys; h=ctypes.CDLL(sys.argv[1]);print(h.patchelf_first_spelling_value() if len(sys.argv)>2 else "opened")'
 r=subprocess.run([sys.executable,'-c',code,p]+(['provider'] if provider else []),capture_output=True)
 return [r.returncode,r.stdout.decode(errors='replace').strip(),r.stderr.decode(errors='replace').strip()]
def obs(p):
 b=p.read_bytes(); u=lambda f,o:struct.unpack_from('<'+f,b,o)
 po,so=u('QQ',32);pe,pn,se,sn,si=u('5H',54)
 ps=[u('II6Q',po+pe*i) for i in range(pn)];ss=[u('IIQQQQIIQQ',so+se*i) for i in range(sn)]
 ph=next(x for x in ps if x[0]==2); ds=next(x for x in ss if x[1]==6)
 def addr(va,n):
  ls=[l for l in ps if l[0]==1 and l[3]<=va and va+n<=l[3]+l[5]]
  assert len(ls)==1,ls
  return ls[0][2]+va-ls[0][3]
 def header(x,n):return list(u('I'*n,x))
 def name(s):
  so=ss[si][4]+s[0];return b[so:b.index(b'\0',so)].decode()
 result={};loc={}
 for s in ss:
  if s[1] in (5,0x6ffffff6):
   k={5:'sysv',0x6ffffff6:'gnu'}[s[1]]
   result[k]={'sectionName':name(s),'sectionFile':s[4],'sectionVA':s[3],'sectionSize':s[5],
      'sectionWords':header(s[4],2 if k=='sysv' else 4),'sectionDigest':hashlib.sha256(b[s[4]:s[4]+s[5]]).hexdigest()}
 dyn=addr(ph[3],ph[5]); assert dyn==ph[2]
 for o in range(dyn,dyn+ph[5],16):
  t,va=u('QQ',o)
  if t==0:break
  if t not in (4,0x6ffffef5):continue
  k='sysv' if t==4 else 'gnu';n=2 if k=='sysv' else 4
  f=addr(va,4*n);res=result[k];res.update(actualVA=va,actualFile=f,actualWords=header(f,n),dynamicRow=o,owners=[name(s) for s in ss if s[1]!=8 and s[4]<=f and f<s[4]+s[5]])
  # Independently read section-selected DYNAMIC.
  sr=[v for a in range(ds[4],ds[4]+ds[5],16) for tag,v in [u('QQ',a)] if tag==t]
  res['sectionCoordinates']=sr;loc[k]=(o+8,res['sectionVA'])
 return result,loc
result={}
for label in ('.gnu.hash','cpp.gnu.hash','joint.gnu.hash','cpp.gnu.hash-lean-linked','cpp.gnu.hash-linked','joint.gnu.hash-lean-linked','joint.gnu.hash-linked'):
 p=src/label; a,loc=obs(p);result[label]={'geometry':a,'open':load(p)}
# Repair exactly one word in C-produced image. Restore that same stale address after Lean adds NEEDED.
p=src/'cpp.gnu.hash';original,loc=obs(p)
def patch(name,source,slot,va):
 data=bytearray(source.read_bytes());struct.pack_into('<Q',data,slot,va)
 dest=out/name;dest.write_bytes(data)
 return {'value':va,'wordFileOffset':slot,'open':load(dest),'geometry':obs(dest)[0]}
result['C-set-one-word-repair']=patch('repaired',p,*loc['gnu'])
p=src/'cpp.gnu.hash-lean-linked';_,loc=obs(p)
result['Lean-add-stale-gnu']=patch('unrepaired',p,loc['gnu'][0],original['gnu']['actualVA'])
# Orthogonal rollback: the Lean encoder zeroes the now unowned storage at
# 0x200 as well as retargeting the lookup. Restore only its old bloom word.
linked=src/'cpp.gnu.hash-lean-linked'
g,loc=obs(linked);goff,actual=loc['gnu']
old=original['gnu'];x=old['actualFile']+8
for pointer in ('correct','stale'):
 for word in ('zero','previous'):
  b=bytearray(linked.read_bytes());struct.pack_into('<Q',b,goff,actual if pointer=='correct' else old['actualVA'])
  struct.pack_into('<I',b,x,0 if word=='zero' else old['actualWords'][2])
  dest=out/('cross-'+pointer+'-'+word);dest.write_bytes(b);v=load(dest,True)
  result[dest.name]={'open':v,'geometry':obs(dest)[0]}
  if pointer=='stale' and word=='previous': assert v[0]==127
  else: assert v[:2]==[0,'73']
(out/'geometry.json').write_text(json.dumps(result,indent=2)+'\n')
for n,r in result.items():
 h=r['geometry']['gnu'];print(n,r['open'][0],hex(h['actualVA']),hex(h['sectionVA']),h['actualWords'],h['owners'])
