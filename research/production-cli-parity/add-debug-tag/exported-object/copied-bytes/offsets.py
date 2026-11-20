from pathlib import Path
import json,struct,subprocess
import argparse
parser=argparse.ArgumentParser()
for name in ("base","qemu","sysroot","cli","main","out"):
 parser.add_argument("--"+name,type=Path,required=True)
args=parser.parse_args()
base,q,sysroot,cli=args.base,args.qemu,args.sysroot,args.cli
args.out.mkdir()
def guest(p):
 return subprocess.run([q,'-L',sysroot,'-E','LD_LIBRARY_PATH='+str(p.resolve()),args.main.resolve()],capture_output=True,check=True).stdout.hex()
report={}
for delta in [-4,-3,-2,-1,0,1,4]:
 b=bytearray(base.read_bytes()); pos=struct.unpack_from('<I',b,32)[0]; ents,n=struct.unpack_from('<HH',b,46); sh=[struct.unpack_from('<10I',b,pos+i*ents) for i in range(n)]
 count=0
 for h in sh:
  if h[1] not in (2,11): continue
  for p in range(h[4],h[4]+h[5],16):
   idx=struct.unpack_from('<I',b,p)[0]+sh[h[6]][4]
   if b[idx:b.index(0,idx)]==b'oldcell':
    a=struct.unpack_from('<I',b,p+4)[0];struct.pack_into('<I',b,p+4,a+delta);count+=1
 assert count==2
 src=args.out/str(delta)/'source';dst=src.parent/'edited'
 src.mkdir(parents=True);dst.mkdir();so=src/'libprobe.so';so.write_bytes(b);subprocess.run([cli,'--add-debug-tag','--output',dst/'libprobe.so',so],check=True)
 report[delta]=[guest(src),guest(dst)]
(args.out/'observations.json').write_text(json.dumps(report,indent=2)+'\n'); print(report)
