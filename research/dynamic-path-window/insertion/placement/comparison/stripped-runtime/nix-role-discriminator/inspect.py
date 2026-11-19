#!/usr/bin/env python3
"""Read-only, fixed-input comparison of actual static qualifier elections and ELF runtime roles."""
import argparse,hashlib,json,pathlib,struct
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input',required=True,type=pathlib.Path);p.add_argument('--sha256',required=True);p.add_argument('--out',required=True,type=pathlib.Path);a=p.parse_args();b=a.input.read_bytes();assert hashlib.sha256(b).hexdigest()==a.sha256;assert b[:6]==b'\x7fELF\x02\x01' and struct.unpack_from('<H',b,18)[0]==183
ph=struct.unpack_from('<Q',b,32)[0];stride,count=struct.unpack_from('<HH',b,54);ps=[dict(zip(('kind','flags','offset','address','physical','filesz','memsz','align'),struct.unpack_from('<IIQQQQQQ',b,ph+i*stride)),index=i)for i in range(count)]
def mapped(va,size):
 rs=[r['offset']+va-r['address']for r in ps if r['kind']==1 and r['address']<=va and va+size<=r['address']+r['filesz']];assert len(rs)==1,(va,size,rs);assert rs[0]+size<=len(b);return rs[0]
def one(xs):assert len(xs)==1,len(xs);return xs[0]
dyn=one([r for r in ps if r['kind']==2]);assert mapped(dyn['address'],dyn['filesz'])==dyn['offset'];dynamic=[]
for off in range(dyn['offset'],dyn['offset']+dyn['filesz'],16):
 t,v=struct.unpack_from('<QQ',b,off);dynamic.append([t,v])
 if t==0:break
assert dynamic[-1][0]==0
value=lambda t:one([v for k,v in dynamic if k==t])
strva=value(5);strsize=value(10);strfile=mapped(strva,strsize)
def txt(base,size,idx):assert idx<size;return b[base+idx:b.index(0,base+idx,base+size)].decode()
runtime={'PT_DYNAMIC':dyn,'dynamic_rows':len(dynamic)-1,'DT_PLTGOT':[],'DT_STRTAB':{'address':strva,'offset':strfile,'size':strsize}}
for t,v in dynamic:
 if t==3:
  off=mapped(v,8);runtime['DT_PLTGOT'].append({'address':v,'offset':off,'file_word':struct.unpack_from('<Q',b,off)[0]})
# Only now use SHT/static data, following qualifiedSites exact name/owner/value selections.
sh=struct.unpack_from('<Q',b,40)[0];ss,sn,si=struct.unpack_from('<HHH',b,58);assert ss==64;secs=[struct.unpack_from('<IIQQQQIIQQ',b,sh+i*64)for i in range(sn)];names=secs[si];named=[{'name':txt(names[4],names[5],r[0]),'index':i,'raw':r}for i,r in enumerate(secs)]
dynamic_section=one([s for s in named if s['raw'][1]==6]);symtab=one([s for s in named if s['raw'][1]==2]);sr=symtab['raw'];strings=secs[sr[6]];assert sr[9]==24 and sr[5]%24==0 and strings[1]==3
symbols=[]
for at in range(sr[4],sr[4]+sr[5],24):
 name,info,other,owner,val,size=struct.unpack_from('<IBBHQQ',b,at);symbols.append({'name':txt(strings[4],strings[5],name),'bind':info//16,'type':info%16,'owner':owner,'value':val,'size':size,'at':at})
label=one([s for s in symbols if s['name']=='_DYNAMIC']);got=one([s for s in named if s['name']=='.got']);gr=got['raw'];assert gr[1]==1 and gr[5]>=8;gotword=struct.unpack_from('<Q',b,gr[4])[0]
qualifier={'SYMTAB_count':sum(s['raw'][1]==2 for s in named),'_DYNAMIC':label,'selected_dynamic_section':{'index':dynamic_section['index'],'address':dynamic_section['raw'][3],'offset':dynamic_section['raw'][4],'size':dynamic_section['raw'][5]},'got_section':{'index':got['index'],'address':gr[3],'offset':gr[4],'size':gr[5],'first_file_word':gotword},'checks_before_GOT0':{'SHT_DYNAMIC_address_equals_root':dynamic_section['raw'][3]==dyn['address'],'_DYNAMIC_local':label['bind']==0,'_DYNAMIC_owner_ABS_or_selected':label['owner']in(65521,dynamic_section['index']),'_DYNAMIC_value_equals_root':label['value']==dyn['address']},'GOT0_equals_root':gotword==dyn['address'],'got_plt_section_cross_check':[{'index':s['index'],'address':s['raw'][3],'offset':s['raw'][4],'size':s['raw'][5],'first_file_word':struct.unpack_from('<Q',b,s['raw'][4])[0]}for s in named if s['name']=='.got.plt']}
# Runtime relocation facts at the qualifier-selected .got first word; do not infer its meaning from its section name.
relocations=[]
for tag,size_tag in [(7,8),(23,2)]:
 va=[v for t,v in dynamic if t==tag]
 if not va:continue
 size=value(size_tag);off=mapped(one(va),size);assert size%24==0
 for at in range(off,off+size,24):
  target,info,addend=struct.unpack_from('<QQq',b,at)
  if target==gr[3]:
   sym=info>>32;symoff=mapped(value(6)+24*sym,24);nm,inf,oth,own,val,sz=struct.unpack_from('<IBBHQQ',b,symoff)
   relocations.append({'table_tag':tag,'target_address':target,'relocation_type_numeric':info&0xffffffff,'symbol_index':sym,'symbol_name':txt(strfile,strsize,nm),'symbol_value':val,'symbol_owner':own,'addend':addend})
result={'input_sha256':a.sha256,'bytes':len(b),'runtime_only':runtime,'actual_qualifier_static_selections':qualifier,'runtime_relocations_at_named_got0':relocations,'scope':'Source bytes only. Runtime interpretation derived before any SHT use. Static selections reproduce qualifiedSites; not full Useful admission or loader/native proof.'}
with a.out.open('x')as f:json.dump(result,f,indent=2);f.write('\n')
assert hashlib.sha256(a.input.read_bytes()).hexdigest()==a.sha256;print(a.out)
