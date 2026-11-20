"""Exercise f213's actual original relocation resource on a real cached ELF64LE DSO."""
from pathlib import Path
import argparse,struct,tempfile,subprocess,os
p=argparse.ArgumentParser();p.add_argument("source",type=Path);p.add_argument("lean",type=Path);args=p.parse_args()
source=args.source.read_bytes()
assert source[:6]==b'\x7fELF\x02\x01'
base,=struct.unpack_from('<Q',source,32)
stride,count=struct.unpack_from('<HH',source,54)
rows=[]
for i in range(count):
 k,_,off,_,_,size,_,_=struct.unpack_from('<IIQQQQQQ',source,base+i*stride)
 if k==2:
  for j in range(size//16):
   pos=off+j*16;tag,value=struct.unpack_from('<QQ',source,pos)
   if not tag:break
   rows.append((tag,value,pos))
def one(tag):
 (v,)= [(value,pos)for k,value,pos in rows if k==tag]
 return v
size,szpos=one(8);addr,adpos=one(7);_,flag=one(30)
changes={'duplicate-equal':(flag,8,size),'duplicate-different':(flag,8,size+24),'missing-size':(szpos,0x60000000,size),'unbacked-RELA':(adpos,7,2**64-32)}
with tempfile.TemporaryDirectory()as tmp:
 paths=[args.source.resolve()]
 for key,(pos,tag,value)in changes.items():
  data=bytearray(source);struct.pack_into('<QQ',data,pos,tag,value)
  path=Path(tmp)/key;path.write_bytes(data);paths.append(path)
 short=Path(tmp)/'short-header';short.write_bytes(source[:8]);paths.append(short)
 run = subprocess.run([args.lean,'--run',str(Path(__file__).resolve().with_name('ReaderControls.lean')),*paths],
                      check=True, capture_output=True, text=True)
 expected = ["ok", "error: ambiguous runtime relocation coordinate", "error: ambiguous runtime relocation coordinate",
             "error: missing runtime relocation coordinate", "error: ambiguous or missing LOAD backing"]
 actual = [row.split(" | ")[1:] for row in run.stdout.splitlines()]
 wanted = [[v,v,"actual " + v] for v in expected] + [["view error: truncated ELF header"]]
 if actual != wanted:
  raise ValueError(f"unexpected reader control outcomes: {actual}")
 print(run.stdout, end="")
