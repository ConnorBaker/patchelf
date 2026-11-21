import hashlib,json,subprocess,sys,struct
from pathlib import Path
z=Path(sys.argv[1]).resolve();repo=sys.argv[2];cpp=Path(sys.argv[3]);wanted='/packages/relocated/toolchain/lib/ld.so.1'
def sha(b):return hashlib.sha256(b).hexdigest()
def interp(b):
 e='<' if b[5]==1 else '>'; wide=b[4]==2
 ph=struct.unpack_from(e+('Q' if wide else 'I'),b,32 if wide else 28)[0];sz,n=struct.unpack_from(e+'HH',b,54 if wide else 42)
 for i in range(n):
  p=struct.unpack_from(e+('IIQQQQQQ' if wide else 'IIIIIIII'),b,ph+sz*i)
  if p[0]==3:
   pos,l=(p[2],p[5]) if wide else (p[1],p[4]); return b[pos:pos+l].split(b'\0',1)[0]
 raise ValueError()
def run(t,src,flags):
 dst=z/'print-out';dst.write_bytes(b'sentinel');dst.chmod(0o750);before=src.read_bytes()
 r=subprocess.run([t,*flags,'--output',dst,src],capture_output=True)
 assert src.read_bytes()==before
 return dict(rc=r.returncode,stdout=r.stdout.hex(),err=r.stderr.decode(),output=sha(dst.read_bytes()) if r.returncode==0 else None,visible=interp(dst.read_bytes()).hex() if r.returncode==0 else None,preserved=dst.read_bytes()==b'sentinel' and dst.stat().st_mode&0o777==0o750)
out={}
for arch in ['i386','armhf','s390','mips']:
 s=z/arch
 if arch!='mips':s.write_bytes(subprocess.check_output(['git','-C',repo,'show','2b4b49d3:tests/no-rpath-prebuild/no-rpath-'+arch]))
 original=interp(s.read_bytes());r={};out[arch]=r;args=['--set-interpreter',wanted]
 for label,t in [('old',z/'oldcmd'),('new',z/'command'),('upstream',cpp)]:
  if label=='old' and (z/'prior-print.json').exists():
   r[label]=json.loads((z/'prior-print.json').read_text())[arch]['old'];continue
  rr={};r[label]=rr
  for op,flags in [('edit',args),('printed',['--print-interpreter',*args]),('reverse',[*args,'--print-interpreter'])]:
   rr[op]=run(t,s,flags)
   if op!='edit':assert rr[op]['stdout']==(original+b'\n').hex(),(arch,op,rr)
  if label!='old':
   assert all(x['rc']==0 and x['visible']==wanted.encode().hex() for x in rr.values())
   assert len(set(x['output'] for x in rr.values()))==1
for case,src in [('success','mips'),('refusal','watched-old.src')]:
 s=z/src;h=run(z/'command',s,['--set-interpreter',wanted,'--print-interpreter','--print-interpreter','--force-rpath','--set-rpath','$ORIGIN/lib'])
 assert h['stdout']==(interp(s.read_bytes())+b'\n').hex()
 assert h['rc']==(0 if case=='success' else 1)
 if case=='refusal':assert h['preserved']
 out['group-'+case]=h
(z/'print-controls.json').write_text(json.dumps(out,indent=2)+'\n')
