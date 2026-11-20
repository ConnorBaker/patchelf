"""Compare source qualification, emitted bytes, independently reopened removal, and native execution."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for arg in ('lake', 'mathlib', 'imports', 'sources', 'reopen', 'fixtures', 'provider', 'out'):
    parser.add_argument('--'+arg, type=Path, required=True)
parser.add_argument('--jobs', type=int, default=2)
args = parser.parse_args()
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=False)
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def run(name, *operands):
    path = args.reopen if name == 'DiskRemove' else args.sources/(name+'.lean')
    env = {k:os.environ[k] for k in ('HOME','PATH','LANG','LC_ALL','TMPDIR') if k in os.environ}
    env['LEAN_PATH'] = str(args.imports.resolve())
    return subprocess.run([args.lake.resolve(), 'env', 'lean', '-DwarningAsError=true', '--run',
                           path.resolve(), *operands], cwd=args.mathlib.resolve(), env=env,
                          capture_output=True, text=True, timeout=180)
def check(case):
    dest=out/case
    dest.mkdir()
    (dest/'lib').mkdir()
    provider=dest/'lib/libboth.so'
    shutil.copy2(args.provider,provider)
    source=dest/'source'
    shutil.copy2(args.fixtures/(case+'.elf'),source)
    files=[source,dest/'middle',dest/'output']
    original=sha(source)
    operands=['jmprel',source,'$ORIGIN/lib']
    ready=run('PolicyPackageReady',*operands)
    sentinel=b'existing destination\n'
    for f in files[1:]:
        f.write_bytes(sentinel)
    produced=run('PolicyPackageMain',*operands,*files[1:])
    if case=='nonzero-bucket':
        assert ready.returncode!=0 and produced.returncode!=0,case
        assert all(f.read_bytes()==sentinel for f in files[1:]),case
        return {'case':case,'source':original,'ready':ready.stderr.strip(),
                'edit':produced.stderr.strip(),'sentinels':True}
    assert ready.returncode==produced.returncode==0,(case,ready.stderr,produced.stderr)
    assert 'source sequence ready' in ready.stdout and sha(source)==original
    independent=dest/'reopened'
    reopened=run('DiskRemove',files[1],independent)
    assert reopened.returncode==0 and independent.read_bytes()==files[2].read_bytes(),reopened.stderr
    native=[]
    for i,f in enumerate(files):
        f.chmod(0o755)
        env={'PATH':os.defpath}
        if i!=1:
            env['LD_LIBRARY_PATH']=str(dest/'lib')
        got=subprocess.run([f],cwd=dest,env=env,capture_output=True,timeout=10)
        native.append(got.returncode)
        assert got.returncode==22,(case,i,got.returncode,got.stderr)
    path_rows=[]
    for f in files:
        listing=subprocess.run(['readelf','-dW',f],text=True,capture_output=True,check=True).stdout
        path_rows.append([l.strip() for l in listing.splitlines() if '(RUNPATH)' in l or '(RPATH)' in l])
    assert path_rows[0]==path_rows[2]==[] and len(path_rows[1])==1 and '$ORIGIN/lib' in path_rows[1][0]
    return {'case':case,'ready':ready.stdout.strip(),'files':[sha(f) for f in files],
            'reopened':sha(independent),'provider':sha(provider),'native':native,'path_rows':path_rows}
with concurrent.futures.ThreadPoolExecutor(args.jobs) as workers:
    rows=list(workers.map(check,('boundary','neighbor-zero','neighbor-marker','wide-marker',
                                 'nonzero-bloom','nonzero-bucket')))
(out/'controls.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps(rows,indent=2))
