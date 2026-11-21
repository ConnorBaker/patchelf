"""Reproduce the source-checked comparison using the two documented compiler tiers."""
import argparse,gzip,hashlib,json,os,runpy,shutil,subprocess as sp,sys,tempfile
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for name in ['repo','common','peer','sdk-bin']:p.add_argument('--'+name,type=Path,required=True)
p.add_argument('--tmp-parent',type=Path,default=Path('/dev/shm'))
args=p.parse_args();here=Path(__file__).resolve().parent; sdk=args.sdk_bin.resolve(); repo=args.repo.resolve()
def git(revpath):return sp.check_output(['git','-C',repo,'show',revpath])
pins=json.loads((here/'inputs.json').read_text())
with tempfile.TemporaryDirectory(prefix='joint12-',dir=args.tmp_parent) as tmp:
    tmp=Path(tmp);work=tmp/'lib';work.mkdir();result=tmp/'result'
    rows={}
    for label,donor in [('prior',args.common),('peer',args.peer)]:
        path=tmp/(label+'.json.gz');path.write_bytes(git(pins[label]))
        for name,row in json.loads(gzip.decompress(path.read_bytes())).items():
            rows[name]=(row,donor.resolve())
    for name,(row,donor) in rows.items():
        stem=Path(*name.split('.')); dest=work/stem;dest.parent.mkdir(parents=True,exist_ok=True)
        for ext in ['.lean','.olean',*row['facets']]:
            src=donor/stem.with_suffix(ext);dst=dest.with_suffix(ext)
            try:os.link(src.resolve(),dst)
            except OSError:shutil.copyfile(src,dst)
    sp.run([sys.executable,here/'verify.py','--prefix',work,'--prior',tmp/'prior.json.gz',
            '--peer',tmp/'peer.json.gz','--output',result,'--sdk-bin',sdk],check=True)
    assert json.load(gzip.open(result/'bindings.json.gz'))==json.load(gzip.open(here/'bindings.json.gz'))
    for fname in ['ordinary.py','commands.json','StandaloneCases.lean','standalone.log']:
        (tmp/fname).write_bytes(git(pins['ordinary']+'/'+fname))
    sp.run([sys.executable,tmp/'ordinary.py',tmp,work,sdk,repo],check=True)
    env=dict(os.environ,LEAN_PATH=str(work),ELF_FILES=str(tmp/'ordinary-fixtures'))
    assert sp.check_output([sdk/'lean',tmp/'StandaloneCases.lean'],env=env)==(tmp/'standalone.log').read_bytes()
    (tmp/'fixtures.py').write_bytes(git(pins['mipsSources']+'/fixtures.py'))
    runpy.run_path(str(tmp/'fixtures.py'))['fixtures'](repo,tmp/'mips')
    (tmp/'Regression.lean').write_bytes(git(pins['mipsSources']+'/Regression.lean'))
    cmd=sp.run([sdk/'lean',tmp/'Regression.lean'],env=dict(env,MIPS_REGRESSION=str(tmp/'mips')),capture_output=True,check=True)
    assert cmd.stdout==git(pins['mipsCases']+'/cases.log')
    assert cmd.stderr==git(pins['mipsCases']+'/cases.stderr')
    print('Both caller kernels and 40 command outcomes reproduced')
