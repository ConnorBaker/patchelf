"""Read original PHT, section headers and each named object on the native case-60 image."""
from pathlib import Path
import sys,struct,json,hashlib
root,out=map(Path,sys.argv[1:])
def observe(path):
 b=path.read_bytes();h=struct.unpack_from('<16sHHIQQQIHHHHHH',b);assert h[0][4:6]==b'\x02\x01'
 ph=[struct.unpack_from('<II6Q',b,h[5]+h[9]*i) for i in range(h[10])]
 sh=[struct.unpack_from('<II4QII2Q',b,h[6]+h[11]*i) for i in range(h[12])]
 def read(s):return b[s[4]:s[4]+s[5]]
 def name(names,ix):return names[ix:names.index(0,ix)].decode()
 names=read(sh[h[13]])
 objs=[]
 for sec in sh:
  if sec[1] not in [2,11]:continue
  st=read(sh[sec[6]])
  for i in range(sec[4],sec[4]+sec[5],sec[9]):
   ix,info,_,ordinal,addr,size=struct.unpack_from('<IBBHQQ',b,i)
   if info%16!=1 or not ix or not 0<ordinal<len(sh):continue
   owner=sh[ordinal];rel=addr-owner[3]
   value=(bytes(size) if owner[1]==8 else b[owner[4]+rel:owner[4]+rel+size]) if 0<=rel<=owner[5]-size else None
   mapped=[b[seg[2]+addr-seg[3]:seg[2]+addr-seg[3]+size] if addr+size<=seg[3]+seg[5] else None for seg in ph if seg[0]==1 and seg[3]<=addr and addr+size<=seg[3]+seg[6]]
   objs.append({'name':name(st,ix),'owner':name(names,owner[0]),'addr':addr,'size':size,'sha':hashlib.sha256(value).hexdigest() if value is not None else None,'nominalLoad':list(dict.fromkeys(hashlib.sha256(x).hexdigest() if x is not None else None for x in mapped))})
 return {'phtOffset':h[5],'shtOffset':h[6],'phdrs':ph,'sections':[[name(names,s[0]),*s[1:]] for s in sh],'objects':objs}
items={p.name:observe(p) for p in [root/'native',*sorted(root.glob('*.elf'))]}
summary={}
for k,v in items.items():
 s=items['native'];summary[k]={'phtOffset':v['phtOffset'],'shtOffset':v['shtOffset'],'phdrCount':len(v['phdrs']),'sectionCount':len(v['sections']),'objectCount':len(v['objects']),'registeredObjectsEqual':v['objects']==s['objects']}
(root/'geometry.json').write_text(json.dumps({'summary':summary,'readings':items},indent=2)+'\n')
out.write_bytes(__import__('gzip').compress((root/'geometry.json').read_bytes(),mtime=0))
print(summary)
