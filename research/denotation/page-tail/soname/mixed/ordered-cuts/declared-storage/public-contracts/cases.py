"""Matched upstream FORCE proof scenarios, unforced source cases and the declared-size boundary."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess
import tarfile

HERE=Path(__file__).resolve().parent
CUTS=HERE.parents[1]
def cases(work,sdk):
    force=runpy.run_path(str(CUTS/'public-force/replay.py'))
    ut=force['utils'];orig=ut['invoke']
    def invoke(home,sdk,*args,extra=None):
        prefix=(str(extra)+':') if extra is not None else ''
        return orig(home,sdk,*args,extra=prefix+str(home)+':'+str(work/'native'))
    ut['invoke']=invoke
    fp=next((force['RESEARCH']/'production-cli-parity').glob('*/package-contract/**/index/selected/flag-publication/replay.py'))
    f=runpy.run_path(str(fp))
    witness=runpy.run_path(str(fp.parent/'prepared-choice/from-original/winner/class-effect/fixture.py'))
    zstd=(Path.home()/'.mamba/envs/handheld/lib/libzstd.so.1.5.7').read_bytes()
    assert hashlib.sha256(zstd).hexdigest()=='e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f'
    originals=work/'cases';originals.mkdir(exist_ok=True)
    for n in (40,43,96):
        (originals/str(n)).write_bytes(f['with_os'](f['zero_comment'](zstd),n,1))
    (originals/'529').write_bytes(witness['sampled'](witness['original']()))
    for view in ('actual','covered'):
        stage=work/view; state=work/('work-'+view)
        force['prior']['cases'](state,stage,sdk,view,originals)
        if view=='actual':force['historical'](state,stage,sdk)
    env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':f"{work/'unforced'}:{work/'native'}"}
    stage=work/'unforced'
    runpy.run_path(str(CUTS/'from-original/registered-winner/controls.py'))['run_cases'](sdk,stage,env,originals)
    with tarfile.open(CUTS.parent/'fixtures.tar.gz') as archive: base=archive.extractfile('base').read()
    for n,source,status,msg,output in json.loads((HERE/'default-widths.json').read_bytes()):
        b=bytearray(base);b[0xf0+24+4]=17
        struct.pack_into('<HQQ',b,0xf0+24+6,8,0x400210,n)
        assert hashlib.sha256(b).hexdigest()==source
        original=originals/'width'; original.write_bytes(b)
        dst=originals/'width.out';dst.unlink(missing_ok=True)
        result=subprocess.run([sdk/'lean','--run','PreparedCase.lean',original,'$ORIGIN/../lib/long-directory-name',dst],
                              cwd=stage,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        assert (result.returncode,result.stdout.strip(),hashlib.sha256(dst.read_bytes()).hexdigest() if dst.exists() else None)==(status,msg,output)
