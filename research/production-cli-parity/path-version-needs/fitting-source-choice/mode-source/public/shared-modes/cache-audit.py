from pathlib import Path
import argparse,struct,json,hashlib
p=argparse.ArgumentParser();p.add_argument('cross',type=Path);a=p.parse_args();data=json.loads(a.cross.read_text())
def notes(file):
 b=Path(file).read_bytes();off=struct.unpack_from('<Q',b,40)[0];stride,n,ni=struct.unpack_from('<HHH',b,58);ss=[struct.unpack_from('<IIQQQQIIQQ',b,off+i*stride)for i in range(n)];ns=ss[ni];text=b[ns[4]:ns[4]+ns[5]];out=[]
 for row in ss:
  if text[row[0]:text.find(b'\0',row[0])]==b'.note.nixos.ldcache':out.append(hashlib.sha256(b[row[4]:row[4]+row[5]]).hexdigest())
 return out
out=[]
for c in data['cases']:
 if 'sourceTag'not in c:continue
 before=notes(c['input']);after=notes(c['output'])
 if c['cache']=='present':assert bool(before) and (after==before)==(c['spelling']=='equal')
 else:assert not before and not after
 out.append({'sourceTag':c['sourceTag'],'requestedMode':c['requestedMode'],'spelling':c['spelling'],'cache':c['cache'],'sourceNotes':before,'outputNotes':after})
print(json.dumps(out,indent=2))
