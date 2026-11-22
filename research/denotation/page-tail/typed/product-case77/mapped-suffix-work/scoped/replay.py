"""Bind the scoped product, both source proofs, and ordinary Main at the five suffix sizes."""
import argparse,gzip,hashlib,json,os,shutil,subprocess,sys,tarfile,tempfile
from pathlib import Path

here=Path(__file__).resolve().parent
base='3e473afcfd361dc43eea17ae489b2db0a63924bc'
native='2c06f848fd7d1d265eee0a40aa4ce70f90815f2d4ca44a3f12550a327725190b'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('sdk',type=Path,help='Lean 4.29.1 bin directory')
ap.add_argument('--lower',type=Path,help='optional source/VM-bound 3e flat Main closure')
ap.add_argument('--cli',type=Path,help='CLI Git checkout containing 7802da01 for the cold mode')
ap.add_argument('--native',type=Path,help='compare both VMs and activated files against verified AArch64 3e binary or archive')
args=ap.parse_args();sdk=args.sdk.resolve()
old=json.loads(gzip.decompress((here/'old-bound.gz').read_bytes()))
new=json.loads(gzip.decompress((here/'scoped-bound.gz').read_bytes()))
order=[]
def topo(n):
    if n in order:return
    for d in old[n]['direct']:topo(d)
    order.append(n)
topo('Patchelf.Main')
assert len(old)==len(order)==len(new)==146
affected=set(json.loads((here/'affected.json').read_text()))
with tempfile.TemporaryDirectory(prefix='scoped-mapped-support-') as t:
    w=Path(t);before=w/'complete';after=w/'scoped'
    before.mkdir()
    def git(path,ref):return subprocess.check_output(['git','show',ref],cwd=path)
    (w/'version').write_bytes(git(here,base+':version'))
    def cmd(tree,*argv):
        return subprocess.check_output(argv,cwd=tree,env=os.environ|{'LEAN_PATH':str(tree),'PATH':str(sdk)+os.pathsep+os.environ['PATH']},text=True)
    def build(tree,src):
        src=Path(src)
        cmd(tree,sdk/'lean','-DwarningAsError=true','-o',str(src.with_suffix('.olean')),src)
    def verify(tree,src,rec):
        f=tree/src
        assert sha(f)==rec['source'],f
        ds=[str(p.relative_to(tree).with_suffix('')).replace('/','.') for p in map(Path,cmd(tree,sdk/'lean','--deps',src).splitlines()) if p.is_relative_to(tree)]
        assert ds==rec['direct'],f
        for ext,h in rec['facets'].items():
            assert f.with_suffix(ext).is_file()
            if args.lower:assert sha(f.with_suffix(ext))==h,(f,ext)
    for n in order:
        src=Path(*n.split('.')).with_suffix('.lean')
        f=before/src;f.parent.mkdir(parents=True,exist_ok=True)
        if args.lower:
            donor=args.lower.resolve()/src
            for ext in ['.lean',*old[n]['facets']]:
                shutil.copyfile(donor.with_suffix(ext),f.with_suffix(ext))
        else:
            if n.startswith('Cli.'):
                assert args.cli,'--cli is required for a cold standalone replay'
                data=git(args.cli,'7802da01beb530bf051ab657443f9cd9bc3e1a29:'+str(src))
            else:data=git(here,base+':lean/'+str(src))
            f.write_bytes(data);build(before,src)
        if n.startswith('Patchelf.'):assert f.read_bytes()==git(here,base+':lean/'+str(src))
        verify(before,src,old[n])
    shutil.copytree(before,after)
    cmd(after,'patch','--batch','-p2','-i',here/'candidate.patch')
    for n in order:
        src=Path(*n.split('.')).with_suffix('.lean')
        if n in affected:build(after,src)
        verify(after,src,new[n])
    oldsrc=(before/'Patchelf/CLI/Flags.lean').read_text()
    oldbody=oldsrc.split('open ClassView MappedPathSet in\ndef placedPathPool',1)[1].split('\n/--',1)[0]
    assert ('open ClassView MappedPathSet in\ndef incumbentPlaced'+oldbody) in (here/'PlacedExact.lean').read_text()
    proofs=json.loads((here/'proof.json').read_text())
    for root in ['Hull','Range','Exact','ScopedBinding','PlacedExact']:
        rel=root+'.lean';source=here/(rel) if (here/rel).exists() else here.parent/rel
        s=source.read_text()
        if root=='Exact':s=s.replace('unfold mappedObjectReads hull','unfold mappedObjectReads mappedReadsWithin hull')
        (after/rel).write_text(s);build(after,rel)
        assert sha(after/rel)==proofs[root]['source']
        if args.lower: assert sha((after/rel).with_suffix('.olean'))==proofs[root]['interface']
    cmd(after,sdk/'leanchecker','PlacedExact');cmd(after,sdk/'leanchecker','Patchelf.Main')
    print('Verified 146 modules, 25 source-reverse builds, both final kernels.',flush=True)
    for tree in [before,after]:
        text=cmd(tree,sdk/'lean','-DwarningAsError=true','--run',here/'NarrowOrdinary.lean')
        assert all(l.split()[:2]==['generic','128'] for l in text.splitlines()) and len(text.splitlines())==4
        print(tree.name,text,end='')
    if args.native:
        exe=args.native.resolve()
        if exe.suffix=='.zst':
            with (w/'editor').open('wb') as stream:
                subprocess.run(['zstd','-dqc',exe],stdout=stream,check=True)
            exe=w/'editor';exe.chmod(0o755)
        assert sha(exe)==native
        with tarfile.open(here.parent.parent/'masked-section-layout/fixtures.tar.gz') as f:
            (w/'base').write_bytes(f.extractfile('inputs/base').read())
        cmd(w,sys.executable,here.parent/'profile.py',w,exe,w/'base')
        (w/'MainOnly.lean').write_text('import Patchelf.Main\n')
        result=cmd(w,sys.executable,here/'compareMain.py',w,sdk)
        print(result,end='')
