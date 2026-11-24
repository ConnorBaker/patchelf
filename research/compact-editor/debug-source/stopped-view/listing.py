import struct,subprocess
from pathlib import Path
b=Path('early.elf').read_bytes()
ph,sh=struct.unpack_from('<QQ',b,32);pe,pn,se,sn,ns=struct.unpack_from('<HHHHH',b,54)
p=next(ph+pe*i for i in range(pn) if struct.unpack_from('<I',b,ph+pe*i)[0]==2)
s=next(sh+se*i for i in range(sn) if struct.unpack_from('<I',b,sh+se*i+4)[0]==6)
pos,size=struct.unpack_from('<QQ',b,s+24)
i=next(i for i in range(size//16) if not struct.unpack_from('<Q',b,pos+16*i)[0])
for name,length in [('through-null',16*(i+1)),('tag-without-operand',16*i+8),('before-null',16*i),('partial-after-null',16*(i+1)+1)]:
    out=bytearray(b)
    struct.pack_into('<Q',out,p+32,length)
    struct.pack_into('<Q',out,s+32,length)
    Path('bounded').write_bytes(out)
    for t in ['upstream','ordinal','put']:
      res=subprocess.run(['./'+t,'--print-needed','bounded'],capture_output=True)
      print(name,t,res.returncode,res.stdout,res.stderr)
