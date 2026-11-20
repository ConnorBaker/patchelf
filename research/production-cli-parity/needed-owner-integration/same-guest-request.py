"""Replay the two guest scripts using their own working directory as an operand, held fixed across writers."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

p=argparse.ArgumentParser(description=__doc__)
for opt in ('mirror','fixtures','out','qemu','sysroot','strip','baseline','candidate'):
    p.add_argument('--'+opt,type=Path,required=True)
a=p.parse_args()
out=a.out.resolve()
out.mkdir(exist_ok=False)
tests=out/'tests'
tests.mkdir()
binary=out/'src/patchelf'
binary.parent.mkdir()
names=('header-load-pht-growth','executable-header-rewrite')
for name in ('main-no-pie','main-no-pie-rpath','many-syms-no-pie','notes-after-interp','libfoo.so','libbar.so','libmany-syms.so'):
    (tests/name).symlink_to((a.fixtures/name).resolve())
env={k:os.environ[k] for k in ('PATH','LD_LIBRARY_PATH') if k in os.environ}
env.update(LC_ALL='C',QEMU=str(a.qemu.resolve()),SYSROOT=str(a.sysroot.resolve()),STRIP=str(a.strip.resolve()))
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
replay={}
for label,exe in [('baseline',a.baseline),('candidate',a.candidate)]:
    binary.unlink(missing_ok=True)
    binary.symlink_to(exe.resolve())
    rows=[]
    for name in names:
        script=a.mirror/(name+'.sh')
        with (out/(label+'-'+name+'.log')).open('wb') as log:
            result=subprocess.run(['sh','-ex',script.resolve()],cwd=tests,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=90)
        rows.append({'case':name,'script_sha256':sha(script),'exit':result.returncode,'output':sha(tests/'scratch'/name/'main')})
    replay[label]={'executable':sha(exe),'rows':rows}
(out/'result.json').write_text(json.dumps(replay,indent=2)+'\n')
