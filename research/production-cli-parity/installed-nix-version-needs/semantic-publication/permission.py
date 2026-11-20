"""Check the write/chmod boundary on the mixed ELF in both process environments."""
import argparse, hashlib, json, os, subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('editor','source','work'):
    p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args()
a.work.mkdir()
results=[]
for debug in (False,True):
    for fresh in (False,True):
        dst=a.work/('output-%s-%s'%(debug,fresh))
        if not fresh:
            dst.write_bytes(b'sentinel')
            dst.chmod(0o640)
        env=dict(os.environ,PATH='/no-chmod-in-this-environment')
        env.pop('PATCHELF_DEBUG',None)
        if debug: env['PATCHELF_DEBUG']='1'
        run=subprocess.run([a.editor.resolve(),'--force-rpath','--set-rpath','$ORIGIN/alternate','--output',dst,a.source],env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        mode=dst.stat().st_mode & 0o777
        assert run.returncode==(1 if fresh else 0),(run.returncode,run.stderr)
        assert fresh or mode==0o640
        results.append(dict(debug=debug,fresh=fresh,exit=run.returncode,mode=oct(mode),sha=hashlib.sha256(dst.read_bytes()).hexdigest(),stderr=run.stderr.decode()))
print(json.dumps(results,indent=2))
