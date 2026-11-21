"""Replay the pure placement, source-licensed cleanup, checks and publication on two installed Conda DSOs."""
import argparse,gzip,hashlib,json,os,shutil,struct,subprocess as sp,sys,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
repo=Path(sp.check_output(['git','rev-parse','--show-toplevel'],cwd=here,text=True).strip())
elig=here.parents[1]/'eligibility'
sys.dont_write_bytecode=True
sys.path.insert(0,str(elig))
from prefix import materialize,digest

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('sdk',type=Path);p.add_argument('--lower',type=Path)
p.add_argument('--cli',type=Path,default=repo/'lean/.lake/packages/Cli')
p.add_argument('--libs',type=Path,default=Path.home()/'.mamba/envs/handheld/lib')
a=p.parse_args();sdk=a.sdk.resolve()
pin='027bebb85';rel='lean/Patchelf/Elf/MappedPathSet.lean'
with tempfile.TemporaryDirectory(prefix='conda-pool-choice-replay-') as t:
    d=Path(t);lo=a.lower.resolve() if a.lower else d/'lower'
    if not a.lower: materialize(repo,sdk,lo,a.cli.resolve())
    records=json.loads(gzip.decompress((elig/'product-bindings.json.gz').read_bytes()))
    for n,r in records.items():
        f=lo/Path(*n.split('.'))
        assert digest(f.with_suffix('.lean'))==r['source'],n
        for ext,h in r['facets'].items():assert digest(f.with_suffix(ext))==h,(n,ext)
    env=os.environ|{'LEAN_PATH':f'{d}:{lo}','PATH':f'{sdk}:'+os.environ['PATH']}
    def run(*args,**kw):return sp.run(args,check=True,env=env,cwd=d,**kw)
    def execleaf(n,*args):return run(sdk/'lean','--run',d/(n+'.lean'),*args)
    for f in here.glob('*.lean'):shutil.copyfile(f,d/f.name)
    mps=sp.check_output(['git','-C',repo,'show',pin+':'+rel],text=True)
    f=d/rel;f.parent.mkdir(parents=True);f.write_text(mps);run('patch','-s','-p1','-i',here/'cleanup-final.patch');s=f.read_text()
    ns='namespace Patchelf.Elf.ClassView.MappedPathSet\n';end='end Patchelf.Elf.ClassView.MappedPathSet\n'
    c=s[s.index('def spellingReadsAt '):s.index('def finish ')].replace('def cleanup (','def cleanupTrial (')
    (d/'Cleanup.lean').write_text('import Patchelf.Elf.MappedPathSet\n'+ns+c+end)
    body=mps[mps.index('def moveRawPool '):mps.index('def retainsCounted ')].replace('def moveRawPool (src','def template (writer : ByteArray → Words → List Span → Except String ByteArray) (src').replace('DynamicRows.write src words reads','writer src words reads')
    (d/'Move.lean').write_text('import License\n'+ns+'open StoredNeeded\n'+body+'def fastMove := template LicenseTrial.write\ntheorem same : fastMove = moveRawPool := (congrArg template LicenseTrial.write_eq).trans (show template DynamicRows.write = moveRawPool from rfl)\n#print axioms same\n'+end)
    (d/'Fast.lean').write_text('import Move\n'+(d/'Probe.lean').read_text().replace('MappedPathSet.moveRawPool','MappedPathSet.fastMove'))
    for n in ['License','Move','Cleanup']:
        run(sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean')
        run(sdk/'leanchecker',n)
    execleaf('Small')
    cases=[('libzstd.so.1.5.7','e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f','c4127cd01cd9d5b1167fabfc7dd5dec3cada18e3b33aaf8dbbd39d3924cc3d28'),('libz.so.1.3.2','c99a8db846910b85d244c5a4188d7a45a3fb93f07cb80c9a4c646a16d7a48bf7','701adc37889b1369c7784eb675a9ae900aff3cae1c6f7adcc4563dcd1583e655')]
    def publish(src,candidate):
        out=d/(candidate.name+'.published');execleaf('Publish',src,candidate,out)
        assert out.read_bytes()==candidate.read_bytes();run(sys.executable,'-B',here/'Independent.py',src,out)
        return out
    for name,h,outsha in cases:
        src=a.libs/name;assert digest(src)==h
        mid=d/name;execleaf('Fast',src,mid);assert digest(mid)==digest(d/(name+'.finish'))==outsha
        publish(src,mid)
    src=a.libs/cases[0][0];mid=d/src.name
    orig=src.read_bytes();b=bytearray(orig);old,new=44014,997918
    # Change only SONAME's pool index to the '/' suffix of the originally selected path.
    rows={struct.unpack_from('<Q',b,i)[0]:i for i in range(0xff2c0,0xff4f0,16)}
    struct.pack_into('<Q',b,rows[14]+8,14781);tail=d/'tail.src';tail.write_bytes(b);tm=d/'tail.moved'
    execleaf('Fast',tail,tm)
    for source,moved,hold,expected,h in [(src,mid,0,[b'XXXXXXXX\0']*2,'7cb3bc1b3985de149b016e8d6732fa12085b5ddd4c905a8439e820f6fe3362ee'),(tail,tm,44015,[b'XOXXXXXX\0',b'XXXXXXX/\0'],'b3ba56979423efdf0a6962960b8acb1042035d9b9fbc55346c219ad9aab812cb')]:
        assert all(moved.read_bytes()[i:i+9]==b'$ORIGIN/\0' for i in [old,new])
        out=d/(source.name+'.clean');execleaf('CleanCase',source,moved,out,str(hold))
        assert [out.read_bytes()[i:i+9] for i in [old,new]]==expected and digest(out)==h
        publish(source,out)
    b=bytearray(orig);b[983145]=mid.read_bytes()[983145];gap=d/'equal-gap';gap.write_bytes(b)
    keep=d/'refusal';keep.write_bytes(b'sentinel')
    r=sp.run([sdk/'lean','--run',d/'Probe.lean',gap,keep],env=env,cwd=d,capture_output=True)
    assert r.returncode!=0 and b'vacant source-zero gap' in r.stderr and keep.read_bytes()==b'sentinel'
    publish(gap,mid)
    print('PASS original placement equality, independent typed checks, source-aware cleanup, actual publication and loader calls')
