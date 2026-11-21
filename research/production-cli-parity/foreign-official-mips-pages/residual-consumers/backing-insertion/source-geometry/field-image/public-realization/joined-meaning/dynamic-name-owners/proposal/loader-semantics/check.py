from pathlib import Path
import struct,subprocess,json,hashlib,shutil,os
W=Path(__file__).resolve().parent
H=lambda b:hashlib.sha256(b).hexdigest()
def parsed(b):
 ph=struct.unpack_from('<I',b,28)[0];ps,pn=struct.unpack_from('<HH',b,42);loads=[struct.unpack_from('<8I',b,ph+i*ps)for i in range(pn)]
 def physical(va):
  return next(p[1]+va-p[2]for p in loads if p[0]==1 and p[2]<=va<p[2]+p[4])
 d=next(p for p in loads if p[0]==2);rows=[]
 for p in range(d[1],d[1]+d[4],8):
  k,v=struct.unpack_from('<II',b,p)
  if k==0:break
  rows.append((k,v,p))
 return rows,physical
# Existing libbar bar() becomes an alternative foo() too. Keep bar unchanged.
def alternate_bar(b):
 b=bytearray(b);rows,phys=parsed(b);tags={k:v for k,v,p in rows};st=phys(tags[5]);sy=phys(tags[6]);ha=phys(tags[4]);nb,nc=struct.unpack_from('<II',b,ha)
 syms=[list(struct.unpack_from('<IIIBBH',b,sy+i*16))for i in range(nc)]
 def name(s):i=st+s[0];return bytes(b[i:b.index(0,i)])
 bar=next(s for s in syms if name(s)==b'bar');g=next(s for s in syms if name(s)==b'__gmon_start__');i=1;syms[i][0]=g[0]+6;p=st+syms[i][0];b[p:p+4]=b'foo\0';syms[i][1:]=bar[1:];syms[i][3]=0x12;struct.pack_into('<IIIBBH',b,sy+i*16,*syms[i])
 def eh(s):
  h=0
  for c in s:
   h=(h<<4)+c;g=h&0xf0000000
   if g:h^=g>>24
   h&=~g
  return h
 buckets=[0]*nb;chain=[0]*nc
 for j,s in enumerate(syms[1:],1):
  k=eh(name(s))%nb
  if not buckets[k]:buckets[k]=j
  else:
   t=buckets[k]
   while chain[t]:t=chain[t]
   chain[t]=j
 struct.pack_into('<'+'I'*(nb+nc),b,ha+8,*(buckets+chain));return bytes(b)
q=W/'kit/usr/bin/qemu-mipsel-static';root=W/'kit/cross-mips/prefix/usr/mipsel-linux-gnu';ld=root/'lib/ld.so.1';pkg=W/'pkg';pkg.mkdir(exist_ok=True)
(pkg/'libbar.so').write_bytes(alternate_bar((W/'libbar.elf').read_bytes()))
app=W/'source.elf';app.chmod(0o755);records=[]
def guest(label,main,provider):
 (pkg/'libfoo.so').write_bytes(provider)
 p=subprocess.run([q,'-L',root,'-E','LD_LIBRARY_PATH='+str(pkg)+':'+str(root/'lib'),main],env={'LC_ALL':'C','LANG':'C'},text=True,capture_output=True,timeout=15)
 r=dict(label=label,rc=p.returncode,stdout=p.stdout,stderr=p.stderr,main=H(Path(main).read_bytes()),provider=H(provider));records.append(r);print(label,p.returncode,repr(p.stdout[:80]),repr(p.stderr[:250]))
base=(W/'libfoo.elf').read_bytes();guest('no_aux',app,base)
for kind in ['separate','shared']:
 for tail in ['', '.outfalse','.outtrue']:
  guest('aux_'+kind+tail,app,(W/'inputs'/('provider.elf.prepared.'+kind+tail)).read_bytes())
# Turn the same dormant hint into AUDIT, separately on DSO and main.
def audit(b):
 b=bytearray(b);rows,_=parsed(b);pos=next(p for k,v,p in rows if k==0x70000012);ix=next(v for k,v,p in rows if k==1);struct.pack_into('<II',b,pos,0x6ffffefc,ix);return bytes(b)
guest('audit_DSO',app,audit(base))
main=W/'main-audit.elf';main.write_bytes(audit(app.read_bytes()));main.chmod(0o755);guest('audit_MAIN',main,base)
(W/'results.json').write_text(json.dumps(dict(records=records,kit={str(p.relative_to(W/'kit')):H(p.read_bytes())for p in [q,ld,root/'lib/libc.so.6']},alternateBar=H((pkg/'libbar.so').read_bytes())),indent=2)+'\n')
assert records[0]['rc']==46
assert all(r['rc']==34 for r in records if r['label'].startswith('aux_separate'))
assert all(r['rc']==46 for r in records if r['label'].startswith('aux_shared'))
assert records[-2]['rc']==46 and records[-2]['stderr']==''
assert 'la_version' in records[-1]['stderr']
