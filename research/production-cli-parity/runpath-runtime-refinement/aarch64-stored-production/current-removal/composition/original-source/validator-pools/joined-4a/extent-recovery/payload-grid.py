from pathlib import Path
import json,subprocess,sys,struct,os
src=Path(sys.argv[1]);run=sys.argv[2];probe=Path(sys.argv[3]);out=Path(sys.argv[4]);out.mkdir(exist_ok=False)
fixture=src.read_bytes();N=len(fixture);P=struct.unpack_from('<Q',fixture,32)[0];typ=0x6ffea000
def make(name,a,b,extra=b''):
 image=bytearray(fixture+extra)
 for i,(kind,off,n) in [(5,a),(6,b)]:
  struct.pack_into('<IIQQQQQQ',image,P+56*i,kind,4,off,0,0,n,n,1)
 path=out/name;path.write_bytes(image);return path
a=make('ordered',(typ,11000,1),(typ,1540+2016,1));b=make('moved',(typ,N,1),(typ,N+1,1),b'\0G')
c=make('swapped',(typ,N+1,1),(typ,N,1),b'\0G')
d=make('short',(typ,N,1),(typ,N+1,0),b'\0G')
e=make('new-kind',(typ,N,1),(typ+1,N+1,1),b'\0G')
f=make('empty-at-end',(typ,N,0),(typ,N,0))
g=make('empty-outside',(typ,N+1,0),(typ,N,0))
h=make('truncated',(typ,N-1,2),(typ,N,0))
j={}
for label,l,r in [('moved-identical',a,b),('swapped',a,c),('shorter',a,d),('new-kind',a,e),('empty',f,f),('source-past',g,f),('target-past',f,g),('crosses-end',f,h)]:
 j[label]=subprocess.check_output([run,'--run',probe,l,r],text=True).strip()
print(json.dumps(j,indent=2))
