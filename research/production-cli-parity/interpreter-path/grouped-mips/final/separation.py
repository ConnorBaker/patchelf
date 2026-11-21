import subprocess,sys,struct,os
from pathlib import Path
w=Path(sys.argv[1]).resolve();ip='/packages/relocated/toolchain/lib/ld.so.1';b=w/'base'
subprocess.run([w/'command','--set-interpreter',ip,'--force-rpath','--set-rpath','$ORIGIN/lib','--output',b,w/'mips'],check=True)
o=b.read_bytes();h=struct.unpack_from('<I',o,32)[0];s,n,i=struct.unpack_from('<HHH',o,46);names=struct.unpack_from('<I',o,h+s*i+16)[0];row=next(h+k*s for k in range(n) if o[names+struct.unpack_from('<I',o,h+k*s)[0]:].split(bytes(1),1)[0]==b'.interp')
pos,count=struct.unpack_from('<II',o,row+16);assert o[pos:pos+count]==ip.encode()+bytes(1)
for tag in ['original','separate','longer']:
 a=bytearray(o)
 if tag=='separate':
  struct.pack_into('<I',a,row+16,len(a));a+=o[pos:pos+count]
 if tag=='longer':struct.pack_into('<I',a,row+20,count+1)
 t=w/(tag+'.test');t.write_bytes(a)
 seen=subprocess.check_output([os.environ['SDK']+'/lean','--run',w/'Separation.lean',w/'mips',t,ip],text=True,env=dict(os.environ,LEAN_PATH=str(w/'lib'))).strip()
 print(tag,seen);assert seen=='public=true; sameSpan='+('true' if tag=='original' else 'false')+'; exactCountedSection='+('false' if tag=='longer' else 'true')
