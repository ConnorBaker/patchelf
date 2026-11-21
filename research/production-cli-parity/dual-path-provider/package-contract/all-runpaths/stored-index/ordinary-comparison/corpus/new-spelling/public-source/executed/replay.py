"""Cold minimal027b replay; default stage is removed even after failure."""
import argparse, gzip, hashlib, json, os, re, subprocess, tempfile
from pathlib import Path
PIN='027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6'
CLI='7802da01beb530bf051ab657443f9cd9bc3e1a29'
HERE=Path(__file__).resolve().parent

def command(argv, **kw):
    p=subprocess.run(list(map(str,argv)),text=True,capture_output=True,**kw)
    assert p.returncode==0, (argv,p.returncode,p.stdout,p.stderr)
    return p.stdout

def replay(a,d):
    src=d/'src';lib=d/'lib';src.mkdir();lib.mkdir();env=dict(os.environ,LEAN_PATH=str(lib))
    env['PATH']=str(a.sdk/'bin')+os.pathsep+env.get('PATH','')
    lean=a.sdk/'bin/lean';order=[];sources={}
    def acquire(m):
        if m in sources:return
        package=m=='Cli' or m.startswith('Cli.')
        rel=m.replace('.','/')+'.lean'
        code=command(['git','-C',a.cli if package else a.repo,'show',(CLI if package else PIN)+':'+('' if package else 'lean/')+rel])
        sources[m]=code;deps=[]
        for line in code.splitlines():
            z=re.match(r'\s*(?:(?:public|private|meta)\s+)*import\s+(.*)',line)
            if z:deps += [x for x in z[1].split() if x=='Cli' or x.startswith(('Patchelf.','Cli.'))]
        for x in deps:acquire(x)
        p=src/rel;p.parent.mkdir(exist_ok=True,parents=True);p.write_text(code);order.append(m)
    for m in ['Patchelf.Elf.Parser','Patchelf.Elf.Ops.ReplacePath','Patchelf.Elf.Adapter','Patchelf.CLI.PathRows']:acquire(m)
    assert len(order)==88
    for m in order:
        rel=Path(m.replace('.','/'));out=lib/rel.with_suffix('.olean');out.parent.mkdir(exist_ok=True,parents=True)
        command([lean,'--root='+str(src),'-DwarningAsError=true','-o',out,src/rel.with_suffix('.lean')],env=env)
    for n in ['Canonical.lean','Probe.lean','RunCanonical.lean','ValidateCases.lean']:(d/n).write_bytes((HERE/n).read_bytes())
    command([lean,'--root='+str(d),'-DwarningAsError=true','-o',lib/'Canonical.olean',d/'Canonical.lean'],env=env)
    command([a.sdk/'bin/leanchecker','Canonical'],env=env)
    def run(leaf,*args):return command([lean,'--run',d/leaf,*args],env=env)
    assert hashlib.sha256(a.bash.read_bytes()).hexdigest()=='7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519'
    print(run('Probe.lean',a.bash,'$ORIGIN/../lib'),end='')
    out=d/'bash.out';print(run('RunCanonical.lean',a.bash,'$ORIGIN/../lib',out),end='')
    assert hashlib.sha256(out.read_bytes()).hexdigest()=='dca3b4cc230c49e5d4554878ae26955794772363e3dc6507ec4eae79af65b7fc'
    parent=a.repo/'research/production-cli-parity/path-version-needs/fitting-source-choice/mode-source/public/shared-modes/fixture-bytes.json.gz'
    fixture=json.loads(gzip.decompress(parent.read_bytes()))['forced-1-store.so'];case=d/'version-slot.so';case.write_bytes(bytes.fromhex(fixture))
    print(run('Probe.lean',case,'$ORIGIN/providers'),end='')
    if a.counterexample:
        b=a.counterexample.read_bytes();assert hashlib.sha256(b).hexdigest()=='eb76ce8f0516cc20b001cbe5dae055a3c32bab1b7674d40cd1af84704904f304'
        print(run('Probe.lean',a.counterexample,'Z'),end='');dest=d/'sentinel';dest.write_bytes(b'sentinel')
        assert 'declined not canonical exclusive slot' in run('RunCanonical.lean',a.counterexample,'Z',dest)
        assert dest.read_bytes()==b'sentinel'
    print('PASS actual027b selector, source-derived canonical writer, exact Bash native bytes; no full publication theorem')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--sdk',type=Path,required=True);p.add_argument('--cli',type=Path,required=True);p.add_argument('--bash',type=Path,required=True);p.add_argument('--counterexample',type=Path)
    a=p.parse_args()
    for k in ('repo','sdk','cli','bash'):setattr(a,k,getattr(a,k).resolve())
    with tempfile.TemporaryDirectory(prefix='bash-selector-replay-') as tmp:replay(a,Path(tmp))
