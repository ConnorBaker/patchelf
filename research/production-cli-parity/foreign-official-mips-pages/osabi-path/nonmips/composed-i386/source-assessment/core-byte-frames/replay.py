"""Check the actual three-module research reverse over source-matched parent facets."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

p = argparse.ArgumentParser()
for arg in ('source', 'product', 'sdk'):
    p.add_argument('--' + arg, type=Path, required=True)
a = p.parse_args()
q = Path(__file__).resolve().parent
graph = json.loads(gzip.decompress((q/'bindings.json.gz').read_bytes()))
hashfile = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory() as temp:
    out = Path(temp)
    for n, v in graph['base'].items():
        rel = Path(*n.split('.'))
        d = a.product if n.startswith('Patchelf.') else a.source
        for ext, k in [('.lean', 'source'), ('.olean', 'artifact')]:
            f = d/rel.with_suffix(ext)
            assert hashfile(f) == v[k], f
            dst = out/rel.with_suffix(ext)
            dst.parent.mkdir(parents=True, exist_ok=True)
            if n in ('InstallReader','AppendRow','AppendWrite'):
                if ext == '.lean':
                    shutil.copyfile(f, dst)
            else:
                dst.symlink_to(f.resolve())
                if ext == '.olean':
                    for suffix in ('.olean.private','.olean.server','.ir'):
                        facet = f.with_suffix(suffix)
                        if facet.exists(): (out/rel.with_suffix(suffix)).symlink_to(facet.resolve())
    subprocess.run(['patch','-s','InstallReader.lean',q/'candidate.patch'],cwd=out,check=True)
    env = {**os.environ, 'LEAN_PATH': str(out), 'PATH': str(a.sdk) + os.pathsep + os.environ['PATH']}
    for n in ['InstallReader','AppendRow','AppendWrite']:
        subprocess.run([a.sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean'],cwd=out,env=env,check=True)
    for n,v in graph['candidate'].items():
        rel=Path(*n.split('.')); src=out/rel.with_suffix('.lean')
        assert hashfile(src)==v['source'] and hashfile(out/rel.with_suffix('.olean'))==v['artifact'],n
        direct={}
        for dep in subprocess.check_output([a.sdk/'lean','--deps',src],cwd=out,env=env,text=True).splitlines():
            f=Path(dep)
            if f.is_relative_to(out): direct['.'.join(f.relative_to(out).with_suffix('').parts)]=hashfile(f)
        assert direct==v['direct'],n
    subprocess.run([a.sdk/'leanchecker','AppendWrite'],cwd=out,env=env,check=True)
    print('12 project modules, 13 direct edges, three-source reverse and kernel passed')
