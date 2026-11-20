"""Run the original and linker-spacing cache seeds through the real public edit."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import struct
p = argparse.ArgumentParser(description=__doc__)
for key in ['fixture','writer','output','lean','imports']:
    p.add_argument('--'+key, type=Path, required=True)
a=p.parse_args()
fixture,writer,out,lean,imports = (getattr(a,k).resolve() for k in ['fixture','writer','output','lean','imports'])
out.mkdir(parents=True, exist_ok=False)
here=Path(__file__).resolve().parent
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def run(argv, env=None, expect=0):
    r=subprocess.run(list(map(str,argv)),env=env,cwd=out,capture_output=True)
    if r.returncode!=expect: raise RuntimeError((argv,r.returncode,r.stdout,r.stderr))
    return (r.stdout+r.stderr).decode()
cc=os.environ.get('CC','cc')
run([cc,'-Wl,--build-id=none,--section-start,.interp=0x1000','-Wl,-rpath,$ORIGIN',fixture/'main.c','-L'+str(fixture/'original'),'-lalpha','-lbeta','-o','spaced'])
run([writer,'--build-resolution-cache','--output','with-note','spaced'])
run(['strip','--strip-debug','-o','strip-spaced','with-note'])
cases=[]
for label,src in [('registered',fixture/'cached'),('linked-and-stripped',out/'strip-spaced')]:
    edited=out/(label+'.suffix')
    run([src],os.environ|{'LD_LIBRARY_PATH':str(fixture/'original'),'LD_BIND_NOW':'1'})
    run([writer,'--replace-needed','libalpha.so','alpha.so','--output',edited,src])
    run([edited],os.environ|{'LD_LIBRARY_PATH':str(fixture/'suffix'),'LD_BIND_NOW':'1'})
    observation=run([lean,'--run',here/'CacheWitness.lean',src,edited],os.environ|{'LEAN_PATH':str(imports)+':'+os.environ['LEAN_PATH']})
    cases.append({'case':label,'src':sha(src),'public':sha(edited),'readback':observation.splitlines()})
# GNU strip can move .gnu.hash in the initial seed. Preserve this failed comparator.
diagnostic=run(['strip','--strip-debug','-o','strip-original',fixture/'cached'])
negative=subprocess.run([out/'strip-original'],cwd=out,capture_output=True,env=os.environ|{'LD_LIBRARY_PATH':str(fixture/'original'),'LD_BIND_NOW':'1'})
source=bytearray((out/'strip-spaced').read_bytes())
shoff=struct.unpack_from('<Q',source,40)[0]
shnum=struct.unpack_from('<H',source,60)[0]
shstr=struct.unpack_from('<H',source,62)[0]
strings=struct.unpack_from('<Q',source,shoff+64*shstr+24)[0]
idx=next(i for i in range(shnum) if source[strings+struct.unpack_from('<I',source,shoff+64*i)[0]:].startswith(b'.note.nixos.ldcache\0'))
struct.pack_into('<Q',source,shoff+64*idx+24,0)
(out/'aliased-note').write_bytes(source)
alias=run([lean,'--run',here/'CacheWitness.lean','--drop-stage',out/'aliased-note'],os.environ|{'LEAN_PATH':str(imports)+':'+os.environ['LEAN_PATH']})
assert "ParseError.badMagic" in alias,alias
report={'alias':alias.strip(),'writer':sha(writer),'cases':cases,'strip-original':{'returncode':negative.returncode,'linker-warnings':diagnostic.splitlines(),'runtime':negative.stderr.decode()}}
(out/'receipt.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
