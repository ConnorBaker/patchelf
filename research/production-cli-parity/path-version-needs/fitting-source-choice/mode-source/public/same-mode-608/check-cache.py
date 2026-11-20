"""Compare actual elected named cache descriptors in both generated grids."""
from pathlib import Path
import argparse,json,struct
p=argparse.ArgumentParser();p.add_argument('cases',type=Path);a=p.parse_args()
def cache(f):
 b=f.read_bytes();at=struct.unpack_from('<Q',b,40)[0];stride,n,ni=struct.unpack_from('<HHH',b,58);ss=[struct.unpack_from('<IIQQQQIIQQ',b,at+i*stride)for i in range(n)];nt=ss[ni];names=b[nt[4]:nt[4]+nt[5]];out=[]
 for s in ss:
  if names[s[0]:names.find(b'\0',s[0])]==b'.note.nixos.ldcache':out.append(b[s[4]:s[4]+s[5]])
 return out
count=0
for grid in ['cross','cross-shared']:
 for r in json.loads((a.cases/(grid+'.json')).read_text())['cases']:
  before=cache(Path(r['input']));after=cache(Path(r['output']));assert after==(before if r['spelling']=='equal'else[]),(grid,r);count+=1
print('PASS descriptor checks',count)
