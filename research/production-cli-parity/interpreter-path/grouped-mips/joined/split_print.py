import json,os,struct,subprocess,sys
from pathlib import Path
z=Path(sys.argv[1]).resolve(); b=bytearray((z/'mips').read_bytes())
sh=struct.unpack_from('<I',b,32)[0];sz,n,ni=struct.unpack_from('<HHH',b,46)
nt=struct.unpack_from('<I',b,sh+ni*sz+16)[0];tabs={b[nt+struct.unpack_from('<I',b,sh+i*sz)[0]:].split(b'\0',1)[0].decode():sh+i*sz for i in range(n)}
pool=struct.unpack_from('<II',b,tabs['.dynstr']+12);ip=tabs['.interp']
struct.pack_into('<II',b,ip+12,pool[0]+205,pool[1]+205)
src=z/'different-print.src';src.write_bytes(b);src.chmod(0o755)
o=z/'different-print.dst';o.write_bytes(b'sentinel');o.chmod(0o750)
q=[z/'tools/usr/bin/qemu-mipsel-static','-L',z/'root','-E','LD_LIBRARY_PATH='+str(z/'package/lib'),src]
guest=subprocess.run(q,capture_output=True)
cmd=[z/'command','--print-interpreter','--set-interpreter','/packages/relocated/toolchain/lib/ld.so.1','--output',o,src]
p=subprocess.run(cmd,capture_output=True)
assert guest.returncode==46 and p.stdout==b'/nonexistent\n' and p.returncode==1 and o.read_bytes()==b'sentinel' and o.stat().st_mode&0o777==0o750,(guest,p)
(z/'split-print.json').write_text(json.dumps(dict(sourceGuest=guest.returncode,section='/nonexistent',program='/lib/ld.so.1',printed=p.stdout.decode(),result=p.returncode,reason=p.stderr.decode(),destinationUnchanged=True),indent=2)+'\n')
