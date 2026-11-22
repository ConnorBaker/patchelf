import sys,struct
from pathlib import Path
from inspect import Image
def cases(root):
 for i in ['12','36']:
  x=Image(root/(i+'-original'))
  y=Image(root/(i+'-upstream'))
  j=103 if i=='12' else 55
  for label,z in [('old',x),('fresh',y)]:
   off,a=z.symbol(j)
   def emit(name,m):
    (root/f'{i}-{label}-{name}').write_bytes(m)
   for name,code in [('abs',0xfff1),('common',0xfff2),('xindex',0xffff),('undef',0),('oob',0xfef0)]:
    m=bytearray(z.data);struct.pack_into('<H',m,off+6,code);emit(name,m)
   if i=='12':
    h=z.read('Q',40)[0];w=z.read('H',58)[0];ci=z.names.index('.comment');ti=z.names.index('.text')
    m=bytearray(z.data);m[h+ci*w:h+(ci+1)*w]=m[h+ti*w:h+(ti+1)*w];emit('duplicate',m)
  if i=='36':
   _,a=y.symbol(j)
   m=bytearray(y.data);o=y.offset(a[4])+10
   print('ffi_type_sint32 kind',m[o])
   m[o]=7;emit('object',m)
   m=bytearray(y.data);o=y.offset(y.dt[0x6ffffff0])+2*j
   m[o]=1;emit('version',m)
  h=y.read('Q',40)[0];w=y.read('H',58)[0];j=y.names.index('.dynsym')
  for backing in ('upstream','stale'):
   m=bytearray((root/(i+'-'+backing)).read_bytes())
   newoff=(len(m)+7)//8*8; m.extend(bytes(newoff-len(m)))
   off,size=y.sh[j][4:6];m.extend(y.data[off:off+size]);struct.pack_into('<Q',m,h+j*w+24,newoff)
   (root/(i+'-'+backing+'-declcopy')).write_bytes(m)
  if i=='12':
   h=y.read('Q',40)[0];w=y.read('H',58)[0];ci=y.names.index('.comment')
   m=bytearray(y.data);struct.pack_into('<I',m,h+ci*w,y.sh[y.names.index('.text')][0]);emit('other-name',m)
   m=bytearray(y.data);o=y.offset(0x3b74);assert m[o:o+4]==bytes.fromhex('1f2003d5')
   m[o:o+4]=bytes.fromhex('ff031faa');emit('nop',m)
if __name__=='__main__':cases(Path(sys.argv[1]))
