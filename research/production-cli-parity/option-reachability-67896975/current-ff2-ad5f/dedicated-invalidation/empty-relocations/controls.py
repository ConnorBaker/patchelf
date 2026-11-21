"""Run matched ordinary grouped cached removal on a class/endian MIPS object and its section variants."""
import argparse,hashlib,json,os,struct,subprocess
from pathlib import Path
a=argparse.ArgumentParser()
for x in ('source','base','candidate','sdk','reference','out'):a.add_argument('--'+x,type=Path,required=True)
a=a.parse_args();root=a.out.resolve();root.mkdir();old=a.source.read_bytes()
sha=lambda x:hashlib.sha256(x).hexdigest()
assert sha(old)=='e1cba0cb730904a9c39a7bdb79a4fff0b8d008de31a9b19efa5045a7465e5382'
def inspect(data):
 f='<' if data[5]==1 else '>'; assert data[4]==1
 table=struct.unpack_from(f+'I',data,32)[0];count,names=struct.unpack_from(f+'HH',data,48)
 ss=[struct.unpack_from(f+'10I',data,table+40*j) for j in range(count)]
 def name(s):return data[ss[names][4]+s[0]:].split(b'\0',1)[0].decode()
 return f,table,ss,[name(s) for s in ss]
f,t,ss,names=inspect(old); ix=names.index('.mdebug.abi32');note=names.index('.note.nixos.ldcache');sym=names.index('.dynsym');comment=names.index('.comment'); other=names.index('.symtab')
def edit(data, changes):
 b=bytearray(data)
 for j,k,v in changes:struct.pack_into(f+'I',b,t+40*j+4*k,v)
 return bytes(b)
def rel(k,count=0,flags=0):
 stride=(8 if k==9 else 12);return edit(old,[(ix,1,k),(ix,2,flags),(ix,4,ss[other][4]),(ix,5,count*stride),(ix,6,sym),(ix,7,note),(ix,8,4),(ix,9,stride)])
info=t+40*ix+28
changed=next(o for o,v in enumerate(rel(9)[info:info+4]) if v)
equal=next(o for o,v in enumerate(rel(9)[info:info+4]) if not v)
def alias(k,o):
 return edit(rel(k),[(comment,4,info+o),(comment,5,1)])
variants={'base':old,'empty-rel':rel(9),'empty-rela':rel(4),'empty-info-link':rel(9,flags=0x40),
 'one-rel':rel(9,1),'one-rela':rel(4,1),'alias-changed':alias(9,changed),'alias-equal':alias(4,equal),
 'ignored-progbits':edit(old,[(ix,7,note)]),'info-link-progbits':edit(old,[(ix,7,note),(ix,2,0x40)])}
for name,b in variants.items():(root/(name+'.so')).write_bytes(b)
labels=('changed','absent');result={}
for key,exe in [('base',a.base),('candidate',a.candidate),('reference',a.reference)]:
 rows={};dest=root/key;dest.mkdir()
 for name in variants:
  for label in labels:
   out=dest/(name+'-'+label);out.write_bytes(b'SENTINEL');out.chmod(0o640)
 if key!='reference':
  mod=Path(__file__).with_name('Control.lean')
  cmd=[a.sdk/'lean','--run',mod,root,dest,*variants]
  p=subprocess.run(cmd,env=dict(os.environ,LEAN_PATH=str(exe.resolve())),capture_output=True,check=True,text=True)
  (dest/'stderr').write_text(p.stderr);rcs={tuple(line.split()[:2]):int(line.split()[2]) for line in p.stdout.splitlines()}
 for name,original in variants.items():
  for label in labels:
   o=dest/(name+'-'+label);src=root/(name+'.so')
   if key=='reference':
    r=subprocess.run([exe,'--remove-needed','libfoo.so' if label=='changed' else 'absent-name.so','--output',o,src],capture_output=True)
    rc=r.returncode
   else:rc=rcs[name,label]
   data=o.read_bytes();assert src.read_bytes()==original
   view=None
   if rc==0:
    fmt,table,new,sn=inspect(data); j=sn.index('.mdebug.abi32')
    row=new[j];oldrow=inspect(original)[2][ix]
    view=dict(ordinal=j,name=sn[j],kind=row[1],info=row[7],link=row[6],
      survivingHeaderFieldsEqual=(row[:7]+row[8:]==oldrow[:7]+oldrow[8:]),remainingCache='.note.nixos.ldcache' in sn,
      relocationBytes=data[row[4]:row[4]+row[5]].hex() if row[1] in (4,9) else None)
   rows[name+'-'+label]=dict(rc=rc,input=sha(original),out=sha(data),sentinel=data==b'SENTINEL',identity=data==original,row=view,mode=oct(o.stat().st_mode&0o777))
 result[key]=rows
for n in variants:
 for k in ('base','candidate'):
  r=result[k][n+'-absent'];assert r['rc']==0 and r['identity'],(k,n,r)
 r=result['candidate'][n+'-changed'];before=result['base'][n+'-changed']
 if n in ('empty-rel','empty-rela','empty-info-link','alias-equal'):
  assert before['rc']!=0 and before['sentinel']
  assert r['rc']==0 and r['row']['info']==0 and r['row']['ordinal']==ix and r['row']['survivingHeaderFieldsEqual'] and r['row']['relocationBytes']=='' and not r['row']['remainingCache'],(n,r)
  u=result['reference'][n+'-changed'];assert u['rc']==0 and u['row']['info']==0,(n,u)
 elif n in ('one-rel','one-rela','alias-changed','info-link-progbits'):
  assert r['rc']!=0 and r['sentinel'],(n,r)
 else:assert r['out']==before['out']
assert result['candidate']['ignored-progbits-changed']['row']['info']==note
(root/'results.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
print(ix,note,info,len(variants)*len(labels)*len(result))
