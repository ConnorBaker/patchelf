from pathlib import Path
import subprocess,gzip,struct,sys,json
p=Path(sys.argv[1]);reader=subprocess.check_output(['git','show','cb90a9b7e6edc21a3c260da3e612a50a451c4f40:research/production-cli-parity/cli-completeness-5df/effective-nodeflib/duplicates.py'])
namespace={};exec(reader.decode().split('def main():')[0],namespace);tables=namespace['tables']
sources={}
for width,mach,gitref in [(64,'ppcle','2b4b49d3:tests/endianness/ppc64le/libtest.so'),(64,'ppcbe','2b4b49d3:tests/endianness/ppc64/libtest.so'),(32,'mips','471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/source.gz')]:
 b=subprocess.check_output(['git','show',gitref]);b=gzip.decompress(b) if gitref.endswith('.gz')else b
 e,w,n,s,t,dy=tables(b);assert s==t
 rows,stop=s;print(mach,len(b),stop,dy[4]+dy[5]-stop,[r for r in rows if r[0]in[1,0x6ffffffb,15,29,21]])
 (p/mach).write_bytes(b)
 if mach=='ppcle':
  a=bytearray(b);struct.pack_into(e+w,a,stop+n,0x2244);(p/'stop').write_bytes(a)
 for label,flags in [('absent',[]),('single',[0x20]),('already',[0x820]),('triple',[0x20,0x40,0x100])]:
  a=bytearray(b)
  for k,v,o in rows:
   if k==0x6ffffffb:struct.pack_into(e+w,a,o-n,0x6ffffdf8)
  if stop+(len(flags)+1)*2*n>dy[4]+dy[5]: continue
  for j,f in enumerate(flags):struct.pack_into(e+w*2,a,stop+j*2*n,0x6ffffffb,f)
  (p/(mach+'-'+label)).write_bytes(a)

  if label == 'triple' and mach == 'ppcbe':
   ph=struct.unpack_from(e+'Q',a,32)[0];ps,pn=struct.unpack_from(e+'HH',a,54)
   note=[i for i in range(pn) if struct.unpack_from(e+'I',a,ph+i*ps)[0]==4]
   replacement=note[0] if note else next(i for i in range(pn) if struct.unpack_from(e+'I',a,ph+i*ps)[0]==0x6474e551)
   for name,delta in [('watch-equal',0),('watch-conflict',6)]:
    ob=bytearray(a);pos=stop+n+delta;addr=dy[3]+pos-dy[4]
    struct.pack_into(e+'IIQQQQQQ',ob,ph+replacement*ps,0x600000fb,4,pos,addr,addr,1,1,1)
    (p/(mach+'-'+name)).write_bytes(ob)
