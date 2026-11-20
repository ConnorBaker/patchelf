"""Cross a private nominal and a separately mapped runtime byte with the selected table."""
import argparse,json,os,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for key in ('editor','world','dir','qemu','sysroot'):p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args();a.dir.mkdir()
def run(*argv):
 q=subprocess.run(argv,cwd=a.world,capture_output=True);return [q.returncode,q.stdout.hex(),q.stderr.hex()]
base=(a.world/'different.src').read_bytes()
def ph(b):return [(k,struct.unpack_from('<IIQQQQQQ',b,k)) for k in range(struct.unpack_from('<Q',b,32)[0],struct.unpack_from('<Q',b,32)[0]+56*struct.unpack_from('<H',b,56)[0],56)]
rows=ph(base); note=next(k for k,r in rows if r[0]==4);cut=next(r[5] for k,r in rows if r[0]==1);width=14*56
oldp=(a.world/'different.out').read_bytes();_,oldinterp=next((k,r) for k,r in ph(oldp) if r[0]==3);name=oldp[oldinterp[2]:oldinterp[2]+oldinterp[5]-1]
goals={}
for mode,delta in [('same',28),('different',0),('before',-1),('after',width),('all',0),('none',None)]:
 b=bytearray(base)
 if delta is not None:
  pos=cut+delta
  # Both ancillary rows are reported; their declared file and VA can be different.
  struct.pack_into('<IIQQQQQQ',b,note,0x600000fb,4,cut+0x40,pos,pos,1,(4096-cut if mode=="all" else 1),1)
 source=a.dir/(mode+'.source');out=a.dir/(mode+'.out');source.write_bytes(b);source.chmod(0o755);out.write_bytes(b'sentinel')
 obs=run(a.qemu,'-L',a.sysroot,source)
 edit=run(a.editor,'--set-interpreter',name,'--output',out,source)
 target=None
 if edit[0]==0:
  out.chmod(0o755);target=run(a.qemu,'-L',a.sysroot,out)
 goals[mode]=dict(source=obs,edit=edit,target=target,sentinel=out.read_bytes()==b'sentinel',relative=delta,oldByte=base[cut+delta] if delta is not None else None)
print(json.dumps(goals,indent=2))
