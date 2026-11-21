"""Compile the prior ordinary endpoints against 4f's verified VM Main sources and interfaces."""
import argparse, gzip, json, os, shutil, subprocess as sp, sys, tempfile
from pathlib import Path
a=argparse.ArgumentParser(description=__doc__)
for key in ['repo','sdk-bin']:
    a.add_argument('--'+key,required=True,type=Path)
tier=a.add_mutually_exclusive_group(required=True)
tier.add_argument('--donor',type=Path,help='4f direct compiler source/facet tier with changed/ and selected/ overlays')
tier.add_argument('--flat',type=Path,help='Previously restored matching source/IR/interfaces in one import root')
arg=a.parse_args();repo=arg.repo.resolve();sdk=arg.sdk_bin.resolve();here=Path(__file__).resolve().parent
q='research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command'
branch='research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/action/ordinary-path-set/mixed-publication/shipping/source-total'
def git(path):
    return sp.check_output(['git','-C',repo,'show',path])
with tempfile.TemporaryDirectory(prefix='mixed-command-public-')as tmp:
    d=Path(tmp); (d/'logs').mkdir();(d/'package').mkdir()
    (d/'recover.py').write_bytes(git('2fdd9b70:'+q+'/on-c326/sources.py'))
    sp.run([sys.executable,d/'recover.py',repo,d],check=True)
    (d/'old.gz').write_bytes(git('2741be58:'+q+'/on-31d92/bindings.json.gz'))
    (d/'original.elf').write_bytes(git('2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386'))
    (d/'native.gz').write_bytes(git('5724898e:'+branch+'/native-4f4160d1/bindings.json.gz'))
    (d/'prior-native.gz').write_bytes(git('6d471aa6:research/production-cli-parity/byte-roundtrip/native-31d92/bindings.json.gz'))
    donor=arg.donor.resolve() if arg.donor else d/'donor'
    original=git('4fe231380:'+branch+'/joint-source-4f/ordinary/changed-ledger.gz')
    if arg.flat:
        selected=donor/'selected'
        donor.mkdir(exist_ok=True)
        selected.symlink_to(arg.flat.resolve(),target_is_directory=True)
        (donor/'changed').mkdir()
        (donor/'changed/changed-ledger.gz').write_bytes(original)
    assert (donor/'changed/changed-ledger.gz').read_bytes()==original
    sp.run([sys.executable,here/'verify.py',d,donor,repo,sdk],check=True)
    assert json.load(gzip.open(d/'package/bindings.json.gz'))==json.load(gzip.open(here/'bindings.json.gz'))
    sp.run([sys.executable,here/'audit.py',d],check=True)
    assert json.load(open(d/'package/audit.json'))==json.load(open(here/'audit.json'))
    for k in ['mips','i386','bare']:
        sp.run([sys.executable,d/'previous/controls.py',repo,d,sdk,k],check=True)

    work=d/'joined'
    shutil.copyfile(d/'previous/CacheDefault.lean',work/'CacheDefault.lean')
    env=dict(os.environ,LEAN_PATH=str(work),PATH=str(sdk)+os.pathsep+os.environ['PATH'])
    sp.run([sdk/'lean','-DwarningAsError=true','-o','CacheDefault.olean','CacheDefault.lean'],cwd=work,env=env,check=True)
    sp.run([sdk/'leanchecker','CacheDefault'],cwd=work,env=env,check=True)
