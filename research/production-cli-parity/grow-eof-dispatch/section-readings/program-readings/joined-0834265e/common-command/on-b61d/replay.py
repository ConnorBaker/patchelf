"""Reconstruct the exact joined research inputs and optionally rebuild from the verified 357 tier."""
import argparse, gzip, hashlib, io, json, os, shutil, subprocess as sp, sys, tarfile, tempfile
from pathlib import Path

packet=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--repo',type=Path,required=True)
p.add_argument('--peer',type=Path,help='source plus four facets per module of the verified 357 library')
p.add_argument('--sdk-bin',type=Path)
p.add_argument('--sources-only',action='store_true')
a=p.parse_args()
repo=a.repo.resolve()
product='b61dc956d23b8caf5b8bed53e8d147a956021fec'
base='357a6fc95b31b7819382a364663a8fa4ebc81108'
q='research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command/on-ad5f'
mips='research/production-cli-parity/foreign-official-mips-pages/osabi-path/source-public/f664-mips'
prev='f3d1e3f18d7855047748d23bec55eca92b5b07de:'+q
peers='df127ed8a2b4f9134dc85427494ed96d7612d21e:research/production-cli-parity/byte-roundtrip/encoding-writes/joined-occurrences'
def git(*args):
    return sp.check_output(['git','-C',repo,*args])
def ledger(path):
    return json.load(gzip.open(path))
with tempfile.TemporaryDirectory(prefix='joined-cache-commands-') as temporary:
    d=Path(temporary)
    src=d/'source'
    src.mkdir()
    for name,location in [('prior.gz',prev+'/bindings.json.gz'),('357.gz',peers+'/bindings.json.gz'),
                          ('version',base+':version'),('original.elf','2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386')]:
        (d/name).write_bytes(git('show',location))
    archive=git('show','ea309bee6:'+mips+'/source-overrides.tar.gz')
    with tarfile.open(fileobj=io.BytesIO(archive)) as t:
        overrides={Path(f.name).stem:t.extractfile(f).read() for f in t if f.isfile()}
    routes=json.loads((packet/'routes.json').read_text())
    for k,row in ledger(d/'prior.gz').items():
        if k in routes:
            source=git('cat-file','blob',routes[k][0])
        elif k in overrides and k not in ledger(d/'357.gz'):
            source=overrides[k]
            if hashlib.sha256(source).hexdigest()!=row['source']:continue
        else:continue
        assert hashlib.sha256(source).hexdigest()==row['source'],k
        (src/(k+'.lean')).write_bytes(source)
    for name in ['fam-path','width-expected.log','cross-expected.log']:
        shutil.copyfile(packet/name,d/name)
    sp.run([sys.executable,packet/'family.py',d],cwd=repo,check=True)
    old=ledger(d/'prior.gz')|ledger(d/'width.gz')|ledger(d/'cross.gz')
    external=set(old)-ledger(d/'357.gz').keys()
    for k in external:
        assert hashlib.sha256((src/(k+'.lean')).read_bytes()).hexdigest()==old[k]['source'],k
    sp.run(['patch','--silent',src/'MipsPublication.lean',packet/'MipsPublication.patch'],check=True)
    canonical=ledger(packet/'bindings.json.gz')
    for k in external:
        assert hashlib.sha256((src/(k+'.lean')).read_bytes()).hexdigest()==canonical[k]['source'],k
    print('Research sources verified:',len(external),flush=True)
    if not a.sources_only:
        if not a.peer or not a.sdk_bin:p.error('--peer and --sdk-bin are required for compilation')
        sdk=a.sdk_bin.resolve()
        # build.py hardlinks unmodified read-only input files and unlinks the destination before replacement.
        (d/'lib').symlink_to(a.peer.resolve(),target_is_directory=True)
        sp.run([sys.executable,packet/'build.py',d,product,repo],env=dict(os.environ,LEAN_SDK_BIN=str(sdk)),check=True)
        assert canonical==ledger(d/'bindings.json.gz')
        for sub in ['mips','bare','i386']:
            sp.run([sys.executable,packet/'controls.py',repo,d,sdk,sub],check=True)
        w=d/'joined';shutil.copyfile(packet/'CacheDefault.lean',w/'CacheDefault.lean')
        env=dict(os.environ,LEAN_PATH=str(w),PATH=str(sdk)+os.pathsep+os.environ["PATH"])
        sp.run([sdk/'lean','-DwarningAsError=true','-o','CacheDefault.olean','CacheDefault.lean'],cwd=w,env=env,check=True)
        sp.run([sdk/'leanchecker','CacheDefault'],cwd=w,env=env,check=True)
