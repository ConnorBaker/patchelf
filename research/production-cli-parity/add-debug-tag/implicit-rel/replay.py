"""Check an i386 loader's complete relocated word relative to its image base."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
p=argparse.ArgumentParser(description=__doc__)
for n in ['assembler','linker','candidate','prior','qemu','sysroot','work']:
    p.add_argument('--'+n, required=True, type=Path)
a=p.parse_args()
w=a.work.resolve()
w.mkdir()
here=Path(__file__).parent.resolve()
def build(*argv):
    subprocess.run(argv,cwd=w,check=True)
for source in ['probe','client']:
    build(a.assembler,here/(source+'.S'),'-o',source+'.o')
build(a.linker,'-shared','--hash-style=both','-soname','libprobe.so','-o','libprobe.so','probe.o')
build(a.linker,'-o','main','-dynamic-linker','/lib/ld-linux.so.2','-rpath','$ORIGIN',
      'client.o','-L.','--no-as-needed','-lprobe')
build(sys.executable,here/'materialize.py')
sha=lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
def observe(folder):
    guest=subprocess.run([a.qemu,'-L',a.sysroot,'-E','LD_LIBRARY_PATH='+str(folder),w/'main'],
                         cwd=folder,capture_output=True,timeout=10)
    return dict(file=sha(folder/'libprobe.so'),guest_exit=guest.returncode,guest_stderr=guest.stderr.hex())
r={}
for case in ['tag','next','not-relocated','tag-hidden']:
    src=w/case
    r[case]={'source':observe(src)}
    for n,tool in [('candidate',a.candidate),('prior',a.prior)]:
        out=src/n;out.mkdir()
        proc=subprocess.run([tool,'--add-debug-tag','--output',out/'libprobe.so',src/'libprobe.so'],capture_output=True)
        result=dict(editor_exit=proc.returncode,editor_stderr=proc.stderr.decode())
        if proc.returncode==0: result.update(observe(out))
        r[case][n]=result
print(json.dumps({'cases':r,'tools':{k:sha(getattr(a,k)) for k in ['assembler','linker','candidate','prior','qemu']},
                  'loader':sha(a.sysroot/'lib/ld-linux.so.2')},indent=2))
