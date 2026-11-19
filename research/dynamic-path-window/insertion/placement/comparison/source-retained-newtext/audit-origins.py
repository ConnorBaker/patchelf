#!/usr/bin/env python3
"""Independent ELF64 source-origin audit; actual Lean reader receipt is separate."""
import argparse,hashlib,json,pathlib,struct
ap=argparse.ArgumentParser();ap.add_argument('source',type=pathlib.Path);ap.add_argument('--target',type=pathlib.Path);ap.add_argument('--out',type=pathlib.Path,required=True);a=ap.parse_args();data=a.source.read_bytes();sha=lambda b:hashlib.sha256(b).hexdigest();assert sha(data)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01';assert data[:6]==b'\x7fELF\x02\x01';u=lambda fmt,at:struct.unpack_from('<'+fmt,data,at)
phoff=u('Q',32)[0];shoff=u('Q',40)[0];phsz,phn,shsz,shn,shstr=u('HHHHH',54);assert phsz==56 and shsz==64
programs=[u('IIQQQQQQ',phoff+i*56)for i in range(phn)];sections=[u('IIQQQQIIQQ',shoff+i*64)for i in range(shn)];sn=sections[shstr];names=data[sn[4]:sn[4]+sn[5]];sname=lambda s:names[s[0]:].split(b'\0')[0].decode();byname={sname(s):(i,s)for i,s in enumerate(sections)}
dyn=[p for p in programs if p[0]==2];assert len(dyn)==1;dyn=dyn[0];rows=[]
for pos in range(dyn[2],dyn[2]+dyn[5],16):
 tag,val=u('QQ',pos)
 if tag==0:break
 rows.append((tag,val))
vals=lambda t:[v for k,v in rows if k==t]
def mapped(va,n):
 owners=[p[2]+va-p[3]for p in programs if p[0]==1 and p[3]<=va and va+n<=p[3]+p[5]];assert len(set(owners))==1;return owners[0]
assert len(vals(5))==len(vals(10))==1;size=vals(10)[0];pool=mapped(vals(5)[0],size);assert (pool,size)==(2016,1703);raw=data[pool:pool+size];assert len(raw)==size;assert raw[0]==raw[-1]==0
text=b'$ORIGIN/lib';index=size-len(text)-1;written=(pool+index,pool+size);assert index==1691;assert all(x==0 for x in raw[index:]);refs=[]
def ref(role,idx,origin):
 assert 0<=idx<size;end=raw.index(0,idx);refs.append(dict(role=role,index=idx,terminal=end,physical_start=pool+idx,physical_end_exclusive=pool+end+1,text_hex=raw[idx:end].hex(),origin=origin,nonzero_empty=idx!=0 and idx==end,intersects_new_string=not(pool+end+1<=written[0]or written[1]<=pool+idx)))
for i,(tag,val) in enumerate(rows):
 if tag in [1,14,15,29]:ref('dynamic-string',val,dict(row=i,tag=tag))
assert vals(11)==[24];sym=mapped(vals(6)[0],24);si,ss=byname['.dynsym'];assert ss[4]==sym and ss[5]%24==0 and ss[9]==24 and ss[6]==byname['.dynstr'][0]
for i in range(ss[5]//24):ref('dynsym',u('I',sym+i*24)[0],dict(cell=i,cell_offset=sym+i*24))
# Traverse real source VERNEED lists with their source next/count fields.
if vals(0x6ffffffe):
 at=mapped(vals(0x6ffffffe)[0],16)
 for ni in range(vals(0x6fffffff)[0]):
  version,cnt,file,aux,nxt=u('HHIII',at);ref('verneed-file',file,dict(record=ni,offset=at));v=at+aux
  for j in range(cnt):
   h,flags,other,name,an=u('IHHII',v);ref('vernaux-name',name,dict(record=ni,aux=j,offset=v));v+=an
  at+=nxt
if vals(0x6ffffffc):
 at=mapped(vals(0x6ffffffc)[0],20)
 for vi in range(vals(0x6ffffffd)[0]):
  version,flags,ndx,cnt,h,aux,nxt=u('HHHHIII',at);v=at+aux
  for j in range(cnt):
   name,an=u('II',v);ref('verdaux-name',name,dict(record=vi,aux=j,offset=v));v+=an
  at+=nxt
assert not any(r['intersects_new_string']for r in refs)
suffix=[]
for i,r in enumerate(refs):
 for s in refs[:i]:
  if s['index']<r['index']<s['terminal']and r['terminal']==s['terminal']:suffix.append(dict(longer=s['index'],suffix=r['index'],terminal=r['terminal']))
blocks=[]
for name in ['.dynsym','.gnu.hash','.hash','.gnu.version','.gnu.version_r','.gnu.version_d']:
 if name in byname:
  ix,s=byname[name];blocks.append(dict(name=name,index=ix,offset=s[4],size=s[5],sha256=sha(data[s[4]:s[4]+s[5]])))
report=dict(scope='Independent source-selected raw ELF64 origins; this is not a replacement for actual Lean reader replay',source=str(a.source),source_sha256=sha(data),pool=dict(offset=pool,size=size,first_byte=raw[0],last_byte=raw[-1],last_nonzero=max(i for i,b in enumerate(raw)if b),first_zero_after_last_nonzero=max(i for i,b in enumerate(raw)if b)+1),request_hex=text.hex(),proposed_index=index,changed_window=list(written),references=refs,reference_counts={role:sum(r['role']==role for r in refs)for role in sorted({r['role']for r in refs})},selected_max_terminal=max(r['terminal']for r in refs),selected_intersections=0,nonzero_empty_references=[r for r in refs if r['nonzero_empty']],suffix_examples=suffix[:8],retained_blocks=blocks,zero_tail_counterexample=dict(index=index,before_hex='',after_hex=text.hex(),reason='A hypothetical retained nonzero empty reference here changes meaning; zeros-only admission is insufficient.'))
if a.target:
 target=a.target.read_bytes();assert len(target)==len(data);changes=[i for i,(x,y)in enumerate(zip(data,target))if x!=y];report['target_sha256']=sha(target);report['changed_offsets']=changes;report['actual_selected_texts_preserved']=all(target[r['physical_start']:r['physical_end_exclusive']]==data[r['physical_start']:r['physical_end_exclusive']]for r in refs);report['actual_pool_first_last']=[target[pool],target[pool+size-1]];report['retained_blocks_unchanged']=all(target[b['offset']:b['offset']+b['size']]==data[b['offset']:b['offset']+b['size']]for b in blocks);assert report['actual_selected_texts_preserved']and report['retained_blocks_unchanged']and target[pool+index:pool+size]==text+b'\0'
a.out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:report[k]for k in ['source_sha256','pool','reference_counts','selected_max_terminal','suffix_examples','nonzero_empty_references']}))
