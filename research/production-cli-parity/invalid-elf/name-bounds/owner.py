"""Read the actual local STT_SECTION referent after rewriting an unnamed section."""
from pathlib import Path
import argparse,hashlib,json,struct,subprocess,tempfile
p=argparse.ArgumentParser()
for key in ('fixtures','candidate','cpp','qemu','sysroot','out'):p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args()
def owner(b):
 offset=struct.unpack_from('<Q',b,40)[0];stride,count,names=struct.unpack_from('<HHH',b,58)
 rows=[struct.unpack_from('<IIQQQQIIQQ',b,offset+stride*i) for i in range(count)]
 st=rows[names]; labels=b[st[4]:st[4]+st[5]]
 syms=next(row for row in rows if row[1]==2)
 name,info,other,idx,value,size=struct.unpack_from('<IBBHQQ',b,syms[4]+24)
 assert info==3
 section=rows[idx];n=section[0]
 return {'symbol_index':1,'shndx':idx,'value':value,'name':labels[n:labels.index(0,n)].decode(),'section_address':section[3],'section_bytes':b[section[4]:section[4]+section[5]].hex()}
result={}
with tempfile.TemporaryDirectory() as tmp:
 dest=Path(tmp)/'out'
 for file in ('invalid-unnamed-section','valid-note-addralign-zero'):
  src=a.fixtures/file;before=src.read_bytes();cases={}
  for label,exe in [('source',None),('candidate',a.candidate),('cpp',a.cpp)]:
   target=src
   warning=''
   if exe:
    proc=subprocess.run([exe,'--set-rpath','/x','--output',dest,src],check=True,capture_output=True)
    target=dest;warning=proc.stderr.decode().strip()
    assert subprocess.check_output([a.cpp,'--print-rpath',dest])==b'/x\n'
   body=target.read_bytes()
   g=subprocess.run([a.qemu,'-L',a.sysroot,target],capture_output=True,timeout=8)
   assert g.returncode==0 and g.stdout==b'Hello world\n'
   cases[label]={'sha256':hashlib.sha256(body).hexdigest(),'guest':g.stdout.decode().strip(),'warning':warning}
   if file=='invalid-unnamed-section':cases[label]['symbol']=owner(body)
  assert src.read_bytes()==before
  if file=='invalid-unnamed-section':
   assert cases['source']['symbol']==cases['candidate']['symbol']
   assert cases['cpp']['symbol']['section_address']!=cases['cpp']['symbol']['value']
  result[file]=cases
a.out.write_text(json.dumps(result,indent=2)+'\n')
