import argparse,struct,subprocess,json
from pathlib import Path
p=argparse.ArgumentParser()
for key in ('stage','lean-root','cases','world','qemu','sysroot','sdk'):p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args();a.stage.mkdir();output={}
def ph(b):return struct.unpack_from('<Q',b,32)[0]
def cell(b,i):return ph(b)+i*56
def guest(path):
 q=subprocess.run([a.qemu,'-L',a.sysroot,path],cwd=a.world,capture_output=True);return [q.returncode,q.stdout.decode(),q.stderr.decode()]
for kind in ['reordered','unobserved-neighbor','two-clients','miss-type','miss-VA','miss-filesz','conflicting-clients','retargeted-file','retargeted-live-equal']:
 source,ed=[bytearray((a.cases/('mapped.'+suffix)).read_bytes()) for suffix in ('source','out')]
 if kind=='reordered':
  k=cell(ed,11); l=k+56;ed[k:l],ed[l:l+56]=ed[l:l+56],ed[k:l]
 elif kind=='unobserved-neighbor':
  k=cell(ed,12); l=k+56;ed[k:l],ed[l:l+56]=ed[l:l+56],ed[k:l]
 elif kind=='two-clients':
  for b in (source,ed):struct.pack_into('<Q',b,cell(b,11)+8,32)
 elif kind=='conflicting-clients':
  struct.pack_into('<Q',ed,cell(ed,12)+8,32)
 elif kind.startswith('retargeted'):
  struct.pack_into('<Q',source,cell(source,12)+8,32)
  if kind=='retargeted-live-equal':
   fixed=ed.index(0x40,0x400);struct.pack_into('<Q',ed,cell(ed,12)+8,fixed)
 else:
  if kind=='miss-type':struct.pack_into('<I',ed,cell(ed,12),0x600000fc)
  if kind=='miss-VA':struct.pack_into('<Q',ed,cell(ed,12)+16,33)
  if kind=='miss-filesz':struct.pack_into('<Q',ed,cell(ed,12)+32,0)
 directory=a.stage/kind;directory.mkdir();s,e,o=[directory/x for x in ('source','candidate','out')]
 for f,b in ((s,source),(e,ed)):f.write_bytes(b);f.chmod(0o755)
 q=subprocess.run([a.sdk/'lake','env',a.sdk/'lean','--run',Path(__file__).with_name('Role.lean'),s,e,o],cwd=a.lean_root,capture_output=True); got=None
 if o.exists():o.chmod(0o755);got=guest(o)
 output[kind]=dict(original=guest(s),compact=guest(e),result=got,status=q.returncode,stderr=q.stderr.decode())
print(json.dumps(output,indent=2))
