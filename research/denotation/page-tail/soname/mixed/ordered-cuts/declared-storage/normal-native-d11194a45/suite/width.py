"""Compare complete activated DYNAMIC rows and an independent declared and loaded object."""
import hashlib,json,os,struct,subprocess as sp,sys,tempfile
from pathlib import Path
H=lambda b:hashlib.sha256(b).hexdigest()
TEXT='$ORIGIN/../lib/long-directory-name'
def call(cmd):
 q=sp.run(cmd,capture_output=True,timeout=30);return dict(code=q.returncode,stdout=q.stdout.decode(errors='replace').strip(),stderr=q.stderr.decode(errors='replace').strip())
def table(b):
 p,s=struct.unpack_from('<QQ',b,32);ps,pn,ss,sn,si=struct.unpack_from('<5H',b,54)
 ph=[struct.unpack_from('<II6Q',b,p+i*ps) for i in range(pn)];sh=[struct.unpack_from('<IIQQQQIIQQ',b,s+i*ss) for i in range(sn)]
 dyn=next(x for x in sh if x[1]==6);pd=next(x for x in ph if x[0]==2)
 def rows(pos,size):
  out=[]
  for o in range(pos,pos+size-15,16):
   v=struct.unpack_from('<QQ',b,o);out.append(v)
   if not v[0]:break
  return out
 sym=next(x for x in sh if x[1]==11);np=sh[sym[6]][4]
 sy=next(w for i in range(sym[4],sym[4]+sym[5],24) if (w:=struct.unpack_from('<IBBHQQ',b,i)) and b.startswith(b'_start\0',np+w[0]));owner=sh[sy[3]]
 delta=sy[4]-owner[3];fo=owner[4]+delta
 return dict(sha=H(b),size=len(b),section=[dyn[4],dyn[5]],program=[pd[2],pd[5]],sectionRows=rows(*dyn[4:6]),programRows=rows(pd[2],pd[5]),symbol=[sy[3],delta,sy[5]],fits=0<=delta and delta+sy[5]<=owner[5],declared=b[fo:fo+sy[5]].hex(),rawAfterNull=b[dyn[4]+16*len(rows(*dyn[4:6])):dyn[4]+dyn[5]].hex())
def read(f,validator):
 b=f.read_bytes();r=table(b);n=r['symbol'][2];r['validate']=call([validator,'validate',f]);r['print']=call([validator,'--print-rpath',f]);r['exec']=call([f]);r['loaded']=call([sys.executable,'-IS','-c','import ctypes,sys;l=ctypes.CDLL(sys.argv[1]);print(bytes((ctypes.c_ubyte*int(sys.argv[2])).in_dll(l,"_start")).hex())',f,str(n)]);return r
def run(editor,validator,base,report):
 base=base.read_bytes();rows=[]
 with tempfile.TemporaryDirectory(prefix='declared-reader-') as tmp:
  d=Path(tmp)
  specs=[(n,(),'plain') for n in [1,8,39,40,41,96,120,121]]+[(41,(160,),'payload'),(96,(160,200),'payload'),(41,(167,),'padding')]+[(41,(),k) for k in ['got-alias','shstr-alias']]
  for n,marks,shape in specs:
   bs=bytearray(base);struct.pack_into('<Q',bs,0x118,n)
   for i in marks:bs[0x198+i]=0xb7
   if shape=='got-alias':
    sh=struct.unpack_from('<Q',bs,40)[0];addr=0x198+160
    struct.pack_into('<QQ',bs,sh+6*64+16,0x400000+addr,addr)
   if shape=='shstr-alias':
    sh=struct.unpack_from('<Q',bs,40)[0];s=sh+10*64;pos,size=struct.unpack_from('<QQ',bs,s+24);target=0x198+160;bs[target:target+size]=bs[pos:pos+size];struct.pack_into('<Q',bs,s+24,target)
   f=d/'src';f.write_bytes(bs);f.chmod(0o755);before=read(f,validator);o=d/'out';argv=[editor,'--set-rpath',TEXT,'--output',o,f]
   o.unlink(missing_ok=True);missing=call(argv);created=o.exists();same=bytes(bs)==f.read_bytes()
   o.write_bytes(b'sentinel');o.chmod(0o751);prev=o.stat();result=call(argv);b=o.read_bytes();st=o.stat()
   assert same and f.read_bytes()==bs and missing==result
   row=dict(n=n,marks=marks,shape=shape,original=before,event=result,created=created,mode=oct(st.st_mode&0o777))
   if result['code']:row.update(sentinel=b==b'sentinel',sameInodeTime=(st.st_ino,st.st_mtime_ns)==(prev.st_ino,prev.st_mtime_ns))
   else:row['out']=read(o,validator)
   rows.append(row)
 Path(report).write_text(json.dumps(rows,indent=2)+'\n')
if __name__=='__main__':run(*(Path(k).resolve() for k in sys.argv[1:]))
