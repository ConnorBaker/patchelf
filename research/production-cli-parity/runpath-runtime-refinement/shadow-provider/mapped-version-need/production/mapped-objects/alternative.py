"""Distinguish an unregistered instruction read, two registered objects, and a proposed extra mapping."""
import argparse,hashlib,json,struct,subprocess,tempfile,shutil
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('occurrences','editor','qemu','sysroot'):p.add_argument(k,type=Path)
a=p.parse_args();h=lambda b:hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory() as tmp:
 w=Path(tmp);shutil.copytree(a.occurrences/'a',w/'a');records={}
 for kind in ('hidden','two-objects','two-provider'):
  f=a.occurrences/('shadow-provider' if kind=='two-provider' else 'shadow-object')
  raw=bytearray(f.read_bytes())
  if kind=='hidden':struct.pack_into('<i',raw,0x2029,0x85c0-0x9025)
  else:struct.pack_into('<IIBBH',raw,0x4004+6*16+4,0x8008,6,0x11,0,1)
  def path(label,b):
   destination=w/(kind+label);destination.write_bytes(b);destination.chmod(0o755);return destination
  def observe(f,aux=False):
   settings=['-E','LD_SHOW_AUXV=1'] if aux else []
   g=subprocess.run([a.qemu,'-L',a.sysroot,'-U','LD_PRELOAD','-E','LD_LIBRARY_PATH='+str(w/'a'),*settings,f],capture_output=True,timeout=15)
   return dict(sha256=h(f.read_bytes()),guest=g.returncode,need_address=hex(struct.unpack_from('<I',f.read_bytes(),0x6fc8)[0]),vn_file=struct.unpack_from('<I',f.read_bytes(),0x55a4)[0],old_object_prefix=f.read_bytes()[0x1008:0x100e].hex(),scratch=f.read_bytes()[0x55c0],aux=[l for l in g.stdout.decode(errors='replace').splitlines() if l.startswith(('AT_PHDR:','AT_ENTRY:','AT_PHNUM:','AT_PHENT:'))],diagnostic=g.stderr.decode().strip())
  src=path('-source',raw);dst=path('-out',b'untouched')
  r=subprocess.run([a.editor,'--replace-needed','libchoice.so','other.so','--output',dst,src],capture_output=True,timeout=25)
  row={'source':observe(src,True),'status':r.returncode,'diagnostic':r.stderr.decode().strip()}
  if r.returncode:assert dst.read_bytes()==b'untouched'
  else:row['output']=observe(dst)
  # Finite explicitly named 0x8600 storage, identical to the source until applied here.
  desired=raw.copy();struct.pack_into('<I',desired,0x3f58,31);struct.pack_into('<I',desired,0x6f58,42)
  assert desired[0x101f:0x1028]==desired[0x502a:0x5033]==b'other.so\0'
  chain=desired[0x55a0:0x55c0];struct.pack_into('<I',chain,4,42)
  assert desired[0x5600:0x5620]==bytes(32)
  donor=desired.copy();donor[0x5600:0x5620]=chain;struct.pack_into('<I',donor,0x6fc8,0x8600)
  row['designated_8600']=observe(path('-8600',donor))
  # A distinct estimate using fresh read-only LOAD + copied PHT, never used by the editor.
  b=desired.copy();off=struct.unpack_from('<I',b,28)[0];n=struct.unpack_from('<H',b,44)[0]
  ph=[struct.unpack_from('<8I',b,off+i*32) for i in range(n)]
  align=max([4096]+[t[7] for t in ph if t[0]==1]);up=lambda n:(n+align-1)//align*align
  pos=up(len(b));va=up(max(t[2]+t[5] for t in ph if t[0]==1));size=(n+1)*32;used=size+len(chain)
  assert ph[0][0]==6
  ph[0]=(6,pos,va,va,size,size,4,4);ph.append((1,pos,va,va,used,used,4,align))
  b.extend(bytes(pos-len(b))+b''.join(struct.pack('<8I',*t) for t in ph)+chain)
  struct.pack_into('<I',b,28,pos);struct.pack_into('<H',b,44,n+1);struct.pack_into('<I',b,0x6fc8,va+size)
  row['moved_pht']=dict(relative_address=hex(va),offset=hex(pos),**observe(path('-pht',b),True))
  records[kind]=row
  assert src.read_bytes()==raw
 print(json.dumps(dict(editor=h(a.editor.read_bytes()),cases=records),indent=2))
