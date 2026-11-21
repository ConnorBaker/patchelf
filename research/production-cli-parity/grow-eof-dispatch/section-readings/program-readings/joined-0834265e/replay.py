"""Recover the 210-source union from the prior certified tier and verify its actual imports."""
import argparse,graphlib,gzip,hashlib,json,os,runpy,shutil,subprocess,sys,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
p=argparse.ArgumentParser();p.add_argument('--parent',required=True,type=Path,help='Verified 01a35855 public prefix (195 modules)');p.add_argument('--repo',required=True,type=Path);p.add_argument('--sdk-bin',required=True,type=Path);p.add_argument('--sources-only',action='store_true');p.add_argument('--upstream',type=Path,help='Also replay the grouped 24-command peer comparison')
a=p.parse_args();sdk=a.sdk_bin.resolve()
def git(spec):
    return subprocess.check_output(['git','-C',a.repo.resolve(),'show',spec])
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def load(b):
    return json.loads(gzip.decompress(b))
before=load((here.parent/'bindings.json.gz').read_bytes()); after=load((here/'bindings.json.gz').read_bytes())
origins=load((here/'origins.json.gz').read_bytes())
with tempfile.TemporaryDirectory(prefix='patchelf-public-083-') as temp:
    d=Path(temp);w=d/'lean';w.mkdir();env=dict(os.environ,LEAN_PATH=str(w),PATH=str(sdk)+':'+os.environ['PATH'])
    (d/'version').write_bytes(git('0b94babb4b7da43fda713e8df01c111b86a35556:version'))
    for n,r in after.items():
        stem=Path(*n.split('.'));f=stem.with_suffix('.lean');target=w/f;target.parent.mkdir(exist_ok=True,parents=True)
        if origins[n]=='parent':
            donor=a.parent/f
            assert sha(donor)==before[n]['source'],n
            shutil.copyfile(donor,target)
        elif origins[n]=='product':target.write_bytes(git('0b94babb4b7da43fda713e8df01c111b86a35556:lean/'+f.as_posix()))
        else:target.touch()
    subprocess.run(['patch','--silent','-p1'],input=gzip.decompress((here/'sources.patch.gz').read_bytes()),cwd=w,check=True)
    for n,r in after.items():assert sha((w/Path(*n.split('.'))).with_suffix('.lean'))==r['source'],n
    if a.sources_only:
        print('Recovered and verified all',len(after),'sources');raise SystemExit(0)
    rebuilt=[]
    for n in graphlib.TopologicalSorter({k:list(v['direct']) for k,v in after.items()}).static_order():
        r=after[n];stem=Path(*n.split('.'));f=stem.with_suffix('.lean')
        b=before.get(n)
        if b and r['source']==b['source'] and r['direct']==b['direct'] and r['artifact']==b['artifact'] and r['facets']==b['facets']:
            for ex,h in {'.olean':b['artifact'],**b['facets']}.items():
                donor=(a.parent/stem).with_suffix(ex)
                assert sha(donor)==h,n
                shutil.copyfile(donor,(w/stem).with_suffix(ex))
        else:
            rebuilt.append(n);subprocess.run([sdk/'lean','-s','131072','-DwarningAsError=true','-o',stem.with_suffix('.olean'),f],cwd=w,env=env,check=True)
        for ex,h in {'.olean':r['artifact'],**r['facets']}.items():assert sha((w/stem).with_suffix(ex))==h,(n,ex)
        deps={}
        for child in map(Path,subprocess.check_output([sdk/'lean','--deps',f],cwd=w,env=env,text=True).splitlines()):
            if child.is_relative_to(w):deps['.'.join(child.relative_to(w).with_suffix('').parts)]=sha(child)
        assert deps==r['direct'],n
    subprocess.run([sdk/'leanchecker','-v','Patchelf','GroupedConstruction','Standalone'],cwd=w,env=env,check=True)
    print('Verified:',len(after),'modules,',sum(len(r['direct']) for r in after.values()),'distinct imports,',len(rebuilt),'recompiled')

    subprocess.run([sys.executable,here/'ordinary.py',d,w,sdk,a.repo],check=True)
    shutil.copyfile(here/'StandaloneCases.lean',w/'StandaloneCases.lean')
    results=subprocess.check_output([sdk/'lean','-s','131072','-DwarningAsError=true','StandaloneCases.lean'],cwd=w,env=dict(env,ELF_FILES=str(d/'ordinary-fixtures')))
    assert results==(here/'standalone.log').read_bytes()
    if a.upstream:
        peer=a.upstream.resolve();assert sha(peer)=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
        src=d/'source.elf';shutil.copyfile(d/'ordinary-fixtures/main.elf',src)
        group='72309fd237a936832016d7dede95bb231e42890b:research/production-cli-parity/foreign-official-mips-pages/osabi-path/nonmips/composed-i386/source-assessment/direct-construction/normal-product/semantic-stage/package-set/shared-action/'
        (d/'fixtures.py').write_bytes(git(group+'fixtures.py'))
        runpy.run_path(str(d/'fixtures.py'))['extents'](src,d)
        for name,mode in [('upstream',[]),('different-mode',['--force-rpath'])]:
            subprocess.run([peer,'--set-os-abi','Linux',*mode,'--set-rpath','$ORIGIN/libs','--output',d/(name+'.elf'),src],check=True)
        (w/'Initial.lean').write_text('import GroupedConstruction\n#eval _root_.main ["--set-os-abi","Linux","--set-rpath","$ORIGIN/libs","--output","../actual-main.elf","../source.elf"]\n')
        subprocess.run([sdk/'lean','Initial.lean'],cwd=w,env=env,check=True)
        (w/'CombinedRoleCases.lean').write_bytes(git(group+'RoleCases.lean').replace(b'import Compatibility\n',b''))
        commands=subprocess.check_output([sdk/'lean','-DwarningAsError=true','CombinedRoleCases.lean'],cwd=w,env=env)
        assert commands==git(group+'controls.log')
