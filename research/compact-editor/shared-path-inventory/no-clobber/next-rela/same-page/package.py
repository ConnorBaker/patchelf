import subprocess as sp,sys,ctypes as c,struct
from pathlib import Path
def td(b):
 sh=struct.unpack_from('<Q',b,40)[0];se,sn=struct.unpack_from('<HH',b,58);ss=[struct.unpack_from('<II4QII2Q',b,sh+i*se) for i in range(sn)]
 st=ss[next(s for s in ss if s[1]==11)[6]]
 return st[4],b.index(b'a_symbol_name\0',st[4],st[4]+st[5])-st[4]
def make(d):
 for name,n in [('a_symbol_name',23),('relocated-provider',47)]:
  where=d/name;where.mkdir(exist_ok=True)
  sp.run(['cc','-O2','-fPIC','-shared','-Wl,-soname,libprovided.so','-x','c','-','-o',where/'libprovided.so'],input=f'int supplied(void){{return {n};}}\n'.encode(),check=True)
 k=i=0;obj=d/'client.so'
 for _ in range(6):
  sp.run(['cc','-O2','-fPIC','-shared','-Wl,--disable-new-dtags,-rpath=a_symbol_name',f'-DOLD_OFFSET={k}',f'-DOLD_INDEX={i}','client.c','-La_symbol_name','-lprovided','-ldl','-o',obj],cwd=d,check=True)
  b=obj.read_bytes();off,idx=td(b)
  if (k,i)==(off+idx,idx):return b
  k,i=off+idx,idx
 raise AssertionError('changing layout')
def observations(f):
 l=c.CDLL(str(f.resolve()));l.old_string.restype=l.current_string.restype=c.c_void_p
 a,b=l.old_string(),l.current_string();buf=c.create_string_buffer(14)
 assert l.old_file(buf)==14
 return (l.foo(),b-a,c.string_at(a,14).hex(),c.string_at(b,14).hex(),buf.raw.hex())
if __name__=='__main__': print(observations(Path(sys.argv[1])))
