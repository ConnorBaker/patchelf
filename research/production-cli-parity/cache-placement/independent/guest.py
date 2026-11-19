from pathlib import Path
import argparse
import shutil, subprocess, tempfile, struct, hashlib, json
parser=argparse.ArgumentParser()
for name in ('candidate','source','emulator','sysroot','report-dir'):
    parser.add_argument('--'+name,required=True,type=Path)
options=parser.parse_args()
src,w=options.source.resolve(),options.candidate.resolve()
dest=Path(tempfile.mkdtemp(prefix='x86-',dir=options.report_dir.resolve()))/'main'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
original=sha(src)
assert original=='5dad8837e48cedb2f38fde4069aec998e48fad58affc6a73499d357717e6a41d'
assert sha(w)=='64706bda613f7d6d8e184f9de955469b10ca7e4f9624303931648111c5c2a27b'
shutil.copy2(src,dest)
res=subprocess.run([w,'--add-rpath','0'*6000,dest],capture_output=True)
assert res.returncode==0,res.stderr
res=subprocess.run([options.emulator.resolve(),'-L',options.sysroot.resolve(),'-E','LD_SHOW_AUXV=1',dest],capture_output=True)
raw=dest.read_bytes()
phoff,=struct.unpack_from('<Q',raw,32); stride,count=struct.unpack_from('<HH',raw,54)
rows=[struct.unpack_from('<II6Q',raw,phoff+stride*i) for i in range(count)]
addr=next(row[3] for row in rows if row[0]==6)
cover=[row[3]+phoff-row[2] for row in rows if row[0]==1 and row[2]<=phoff and phoff+count*stride<=row[2]+row[5]]
aux=int(next(s.split(':')[1] for s in res.stdout.decode().splitlines() if s.startswith('AT_PHDR:')),16)
assert res.returncode==0 and cover==[addr] and addr==aux==0x406148 and sha(src)==original,(res.stderr,phoff,addr,aux,cover)
(dest.parent/'result.json').write_text(json.dumps(dict(source=original,output=sha(dest),writer=sha(w),phoff=phoff,count=count,AT_PHDR=aux,cover=cover,guest=res.returncode,stderr=res.stderr.decode()),indent=2)+'\n')
print(dest.parent)
