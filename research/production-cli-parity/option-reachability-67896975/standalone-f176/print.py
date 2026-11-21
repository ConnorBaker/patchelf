"""Hold the original input and interpreter request fixed and add the original print action."""
from pathlib import Path
import argparse,hashlib,json,subprocess,tempfile
p=argparse.ArgumentParser()
for k in ['fixtures','editor','reference','out']:p.add_argument(k,type=Path)
a=p.parse_args();rows=[]
for label,editor in [('candidate',a.editor),('cpp',a.reference)]:
 for arch in ['mips','i386','armhf','s390']:
  src=a.fixtures/arch;h=hashlib.sha256(src.read_bytes()).hexdigest()
  for mode in ['short','long']:
   args=['--set-interpreter','/ld' if mode=='short' else '/packages/relocated/toolchain/lib/ld.so.1','--print-interpreter']
   with tempfile.TemporaryDirectory() as tmp:
    dst=Path(tmp)/'edited';dst.write_bytes(b'sentinel');dst.chmod(0o640)
    r=subprocess.run([editor,*args,'--output',dst,src],capture_output=True)
    retained=dst.read_bytes()==b'sentinel'
    rows.append(dict(arch=arch,source=h,mode=mode,tool=label,args=args,status=r.returncode,stdout=r.stdout.decode(),stderr=r.stderr.decode(),sentinel=retained,destinationMode=oct(dst.stat().st_mode&0o777),output=None if retained else hashlib.sha256(dst.read_bytes()).hexdigest()))
    assert hashlib.sha256(src.read_bytes()).hexdigest()==h
a.out.write_text(json.dumps(rows,indent=2)+'\n')
