from pathlib import Path
import struct,sys
p=Path(sys.argv[1]);out=Path(sys.argv[2]);src=p.read_bytes()
s,=struct.unpack_from('<Q',src,40);w,n,ni=struct.unpack_from('<HHH',src,58)
ss=[struct.unpack_from('<IIQQQQIIQQ',src,s+i*w) for i in range(n)];ns=ss[ni];names=src[ns[4]:ns[4]+ns[5]];ix={names[r[0]:].split(b'\0',1)[0]:i for i,r in enumerate(ss)};i=ix[b'.alternate'];alt=ss[i];dy=ss[ix[b'.dynamic']]
rows={k:j for j in range(dy[4],dy[4]+dy[5],16) if (k:=struct.unpack_from('<Q',src,j)[0])}
size,=struct.unpack_from('<Q',src,rows[2]+8)
for case in ('interior','duplicate','short','typed','zero'):
 b=bytearray(src)
 if case=='interior':
  b[alt[4]+24:alt[4]+24+size]=src[alt[4]:alt[4]+size]
  struct.pack_into('<Q',b,rows[23]+8,alt[3]+24)
 if case=='duplicate':
  r=list(alt);j=ix[b'.comment'];r[0]=ss[j][0];struct.pack_into('<IIQQQQIIQQ',b,s+w*j,*r)
 if case=='short':struct.pack_into('<Q',b,s+w*i+32,size-1)
 if case=='typed':
  r=list(alt);r[1]=4;r[5]=size;r[6]=ix[b'.dynsym'];r[9]=24;struct.pack_into('<IIQQQQIIQQ',b,s+w*i,*r)
 if case=='zero':struct.pack_into('<Q',b,rows[2]+8,0)
 q=out/('watch-'+case);q.write_bytes(b);q.chmod(0o755)
