from pathlib import Path
import sys,struct
from construct import headers
src,folder=map(Path,sys.argv[1:]); raw=src.read_bytes()
_,_,_,sections=headers(raw);syms,=[s for s in sections if s[1]==11]; pool=sections[syms[6]]
text=raw[pool[4]:pool[4]+pool[5]]
symbol=text.index(b'__gmon_start__\0'); path=text.index(b'/old\0')
for mode,add in [('whole',0),('suffix',1)]:
 changed=bytearray(raw)
 n=0
 for off in range(syms[4],syms[4]+syms[5],24):
  if struct.unpack_from('<I',raw,off)[0]==symbol:
   struct.pack_into('<I',changed,off,path+add);n+=1
 assert n==1;to=folder/('alias-'+mode);to.write_bytes(changed);to.chmod(0o755)
