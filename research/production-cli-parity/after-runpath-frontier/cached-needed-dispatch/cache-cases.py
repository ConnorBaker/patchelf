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
run(['strip','--strip-all','-o','strip-all','with-note'])
run([out/'strip-all'],os.environ|{'LD_LIBRARY_PATH':str(fixture/'original'),'LD_BIND_NOW':'1'})
projected=run([lean,'--run',here/'ModelRead.lean',fixture/'cached',out/'strip-spaced',out/'strip-all',out/'aliased-note'],os.environ|{'LEAN_PATH':str(imports)+':'+os.environ['LEAN_PATH']})
assert projected.count('complete production parsed ElfFile equals source-predicted ElfFile')==3
assert projected.count('IsValid=true, validateElfFile=true')==4
assert 'ParseError.badMagic' in projected
poolsection=next(i for i in range(shnum) if source[strings+struct.unpack_from('<I',source,shoff+64*i)[0]:].startswith(b'.dynstr\0'))
pooloff,poolsize=struct.unpack_from('<QQ',source,shoff+64*poolsection+24)
original_index=source.index(b'libalpha.so\0',pooloff,pooloff+poolsize)
struct.pack_into('<Q',source,shoff+64*idx+24,original_index)
(out/'aliased-pool').write_bytes(source)
pool=run([lean,'--run',here/'CacheWitness.lean','--drop-stage',out/'aliased-pool'],os.environ|{'LEAN_PATH':str(imports)+':'+os.environ['LEAN_PATH']})
assert pool.strip()=='postdrop parse accepted'
(out/'sentinel').write_bytes(b'unchanged')
decline=subprocess.run([writer,'--replace-needed','libalpha.so','alpha.so','--output','sentinel','aliased-pool'],capture_output=True,cwd=out)
assert decline.returncode!=0 and b'elected dependency or version requirement' in decline.stderr
assert (out/'sentinel').read_bytes()==b'unchanged'
report={'pool-alias':{'postdrop':pool.strip(),'public':decline.stderr.decode().strip(),'sentinel':'unchanged'},'source-model':projected.splitlines(),'alias':alias.strip(),'writer':sha(writer),'cases':cases,'strip-original':{'returncode':negative.returncode,'linker-warnings':diagnostic.splitlines(),'runtime':negative.stderr.decode()}}
(out/'receipt.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
