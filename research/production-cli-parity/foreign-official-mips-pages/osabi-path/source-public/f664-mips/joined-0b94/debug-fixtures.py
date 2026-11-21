from pathlib import Path as P
import sys,gzip,subprocess as sp,struct
r,d=map(P,sys.argv[1:]);d.mkdir(parents=True,exist_ok=True)
def save(n,b):p=d/n;p.write_bytes(b);p.chmod(0o755)
for n in ['source','libfoo','libbar']:
 save(n,gzip.decompress(sp.check_output(['git','-C',r,'show','b1780f2566d7181a601e4e6bd8c7160a08e613fc:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/'+n+'.gz'])))
for input,name,relative in [('libfoo','free.so',False),('source','full-relative.so',True)]:
 b=bytearray((d/input).read_bytes());u=lambda i:struct.unpack_from('<I',b,i)[0];h=lambda i:struct.unpack_from('<H',b,i)[0]
 ph=next(u(28)+i*h(42) for i in range(h(44)) if u(u(28)+i*h(42))==2)
 sh=next(u(32)+i*h(46) for i in range(h(48)) if u(u(32)+i*h(46)+4)==6)
 o=u(sh+16);count=next(i for i in range(u(sh+20)//8) if u(o+8*i)==0)
 if relative:
  i=next(i for i in range(count) if u(o+8*i)==21);b[o+8*i:o+8*count]=b[o+8*(i+1):o+8*(count+1)];count-=1
 n=(count+1)*8
 for k in [ph+16,ph+20,sh+20]:struct.pack_into('<I',b,k,n)
 save(name,b)
 if relative:continue
 ss=u(32);step=h(46);names=u(ss+h(50)*step+16)
 c=next(ss+i*step for i in range(h(48)) if b[names+u(ss+i*step):].split(b'\0',1)[0]==b'.comment')
 for name,position in [('owned-size.so',ph+16),('neighbor.so',ph+8),('owned-padding.so',o+n)]:
  clone=b.copy()
  for offset,value in [(8,0),(16,position),(20,1),(36,0)]:struct.pack_into('<I',clone,c+offset,value)
  save(name,clone)
