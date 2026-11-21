from pathlib import Path
import json,struct
D=Path(__file__).parent

def versions(b):
 u=lambda off:struct.unpack_from('<I',b,off)[0];h=lambda off:struct.unpack_from('<H',b,off)[0]
 ph=[struct.unpack_from('<8I',b,u(28)+h(42)*i) for i in range(h(44))];sh=[struct.unpack_from('<10I',b,u(32)+h(46)*i)for i in range(h(48))]
 def mapped(va):
  for p in reversed(ph):
   if p[0]==1 and p[4] and (p[2]//4096*4096)<=va<((p[2]+p[4]+4095)//4096*4096):return p[1]//4096*4096+va-p[2]//4096*4096
  raise ValueError('unmapped')
 def tags(off,n):
  r={}
  for p in range(off,off+n,8):
   k,v=struct.unpack_from('<II',b,p)
   if not k:break
   r[k]=v
  return r
 pht=u(28);length=h(42)*h(44);loads=[p for p in ph if p[0]==1]
 main=next((p[2]+pht-p[1]for p in reversed(loads)if p[1]<=pht<p[1]+p[4]),0)
 explicit=next((p[2]for p in reversed(ph)if p[0]==6),0)
 glibc=explicit if explicit else next((p[2]//4096*4096+pht-p[1]//4096*4096 for p in loads if p[1]//4096*4096<=pht and pht+length<=p[1]//4096*4096+((p[2]+p[4]+4095)//4096*4096-p[2]//4096*4096) and p[2]//4096*4096+pht-p[1]//4096*4096!=0),None)
 origins=[mapped(main),pht if glibc is None else mapped(glibc)]
 out=[]
 for origin in origins:
  ps=[struct.unpack_from('<8I',b,origin+h(42)*i)for i in range(h(44))];dp=next(p for p in ps if p[0]==2)
  table=bytes(b[mapped(dp[2]+i)]for i in range(dp[4]));tr={}
  for i in range(0,len(table),8):
   k,v=struct.unpack_from('<II',table,i)
   if not k:break
   tr[k]=v
  va=tr.get(0x6ffffff0)
  out.append(None if va is None else {'pht_origin':origin,'dynamic_va':dp[2],'va':va,'physical':[mapped(va+i)for i in range(4)],'bytes':bytes(b[mapped(va+i)]for i in range(4)).hex()})
 return out

r=json.loads((D/'retention-native.json').read_text());out={}
for name,meta in r['sources'].items():
 src=D/('masks' if name in ['import','already','hidden','lowbits','slot-one','same-request','distinct-request'] else 'retention')/name;before=versions(src.read_bytes());out[name]={'original':before}
 for ed in ['previous','candidate']:
  c=r['cases'][name+'/'+ed+'/path-first']
  if c['status']==0:out[name][ed]=versions((D/'retention-native'/ed/(name+'.path-first')).read_bytes())
assert [v['bytes']for v in out['versym']['original']]==['00000200']*2
assert [v['bytes']for v in out['versym']['candidate']]==['00000200']*2
for n in ['hidden','lowbits','slot-one','distinct-request']:assert [v['bytes']for v in out[n]['original']]==[v['bytes']for v in out[n]['candidate']]
(D/'version-readback.json').write_text(json.dumps(out,indent=2)+'\n');print('PASS re-elected two runtime-role VERSYM bytes: distinguishing and four newly admitted controls retained')
