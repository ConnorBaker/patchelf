"""Verify the lower by source and facet, rebuild its actual reverse and exercise the selected callers."""
from pathlib import Path
import argparse, gzip, hashlib, json, os, shutil, subprocess, tempfile

packet=Path(__file__).resolve().parent
old='8cc2ddd89ce1b11329b593fe1f85c38d5587e7c9'
new='aa21ae9d429362aa2c101928bfa0613d173a827c'
research='e9431b3b2'
area='research/production-cli-parity/foreign-official-mips-pages/'
study=area+'osabi-path/nonmips/composed-i386/source-assessment/'
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    cli=argparse.ArgumentParser()
    for name in ['sdk','repo','base-lib']:
        cli.add_argument('--'+name, type=Path,required=True)
    args=cli.parse_args()
    repo,lib,sdk=(x.resolve() for x in [args.repo,args.base_lib,args.sdk])
    def git(pin,path):
        return subprocess.check_output(['git','-C',repo,'show',pin+':'+str(path)])
    graph=json.loads(gzip.decompress((packet/'bindings.json.gz').read_bytes()))
    assert h(sdk/'lean')==json.loads((packet/'cost.json').read_text())['sdk']
    with tempfile.TemporaryDirectory(prefix='i386-owners-') as temp:
        w=Path(temp); prod=w/'product';proof=w/'proof';proof.mkdir();prod.mkdir()
        (w/'version').write_bytes(git(new,'version'))
        def run(cmd,root,prefix):
            env=dict(os.environ,LEAN_PATH=':'.join(map(str,prefix)),PATH=str(sdk)+':'+os.environ['PATH'])
            return subprocess.run(cmd,cwd=root,env=env,text=True,check=True,stdout=subprocess.PIPE).stdout
        def check(stem,row):
            assert h(Path(str(stem)+'.lean'))==row['source'],stem
            assert h(Path(str(stem)+'.olean'))==row['artifact'],stem
            for ext,v in row['facets'].items():assert h(Path(str(stem)+ext))==v,(stem,ext)
        def compile(stem,root,prefix):
            return run([sdk/'lean','-DwarningAsError=true','-o',stem+'.olean',stem+'.lean'],root,prefix)
        built=set();changed=set()
        def product(n):
            if n in built:return
            row=graph['new-main'][n];stem=n.replace('.','/');p=prod/stem;p.parent.mkdir(exist_ok=True,parents=True)
            for m in row['direct']:product(m)
            if n in ('Patchelf.Elf.ClassPlacement','Patchelf.Main') or changed.intersection(row['direct']):
                p.with_suffix('.lean').write_bytes(git(new,'lean/'+stem+'.lean'))
                compile(stem,prod,[prod]);changed.add(n)
            else:
                check(lib/stem,graph['old-main'][n])
                for ext in set(row['facets'])|{'.lean','.olean'}:
                    Path(str(p)+ext).symlink_to(Path(str(lib/stem)+ext))
            check(p,row);built.add(n)
        product('Patchelf.Main')
        assert len(changed)==50
        run([sdk/'leanchecker','Patchelf.Main'],prod,[prod])
        s=git(old,'lean/Patchelf/Elf/ClassPlacement.lean').decode()
        owner=s[s.index('def transportOwners'):s.index('/--',s.index('def transportOwners'))]
        body=s[s.index('def insertDynamicString'):s.index('def insertPath')]
        if body.rstrip().endswith('-/'):body=body[:body.rfind('/--')]
        (proof/'Historical.lean').write_text('import Patchelf.Elf.ClassPlacement\nopen Patchelf Elf ClassView\nnamespace Historical\n'+owner+body+'\nend Historical\n')
        legacy=git(research,study+'scalar-schedule/Owners.lean').decode().replace('import RoomWords','import RoomWords\nimport Historical').replace('PoolAppend.SymbolOwners','PoolAppend.LegacyOwners').replace('transportOwners v','Historical.transportOwners v')
        (proof/'Legacy.lean').write_text(legacy)
        sources=json.loads((packet/'sources.json').read_text())
        for n,path in sources.items():(proof/(n+'.lean')).write_bytes(git(research,path))
        reff=area+'residual-consumers/backing-insertion/source-geometry/RoomEffect.lean'
        (proof/'RoomEffect.lean').write_bytes(git(research,reff))
        patch=w/'effect.patch';patch.write_bytes(git(research,study+'room-assignments/RoomEffect.patch'))
        subprocess.run(['patch','--silent',proof/'RoomEffect.lean',patch],check=True)
        for n in ('Exact','Owners','Complete'):
            shutil.copyfile(packet/(n+'.lean'),proof/(n+'.lean'))
        for n in 'Room ScalarRead RoomEffect RoomSelection AtEmit RoomScalar RoomWords MoveWords AllocationPrefix SharedFields WordsLaw Owners ComputedStage Historical Legacy Exact Complete'.split():
            compile(n,proof,[proof,prod])
            row=(graph['new-stage']|graph['comparison'])[n]
            check(proof/n,row)
        for root in ('ComputedStage','Complete'):run([sdk/'leanchecker',root],proof,[proof,prod])
        src=w/'input';src.write_bytes(git('2b4b49d3','tests/no-rpath-prebuild/no-rpath-i386'))
        assert h(src)=='abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70'
        (proof/'Cases.lean').write_bytes(git(research,study+'scalar-schedule/OwnerCases.lean')+(packet/'extra-cases.lean.inc').read_bytes())
        actual=run([sdk/'lean','--run','Cases.lean',src],proof,[proof,prod])
        assert actual==(packet/'cases.log').read_text()
        for mode,sha in [('force','c90d0bbb3d85c95c5e26328109872a954f3d65aaa289ea9a18d1e260559ff787'),('run','729a1f08296ef9ae6f1f48b9b115dbc6641b622affc85848f27353cce131d466')]:
            for lower in (lib,prod):
                dest=w/(lower.name+'-'+mode)
                run([sdk/'lean','--run',packet/'FileCases.lean',src,dest,mode],proof,[lower])
                assert h(dest)==sha
                driver = proof/'Driver.lean'
                driver.write_text('import Patchelf.Main\n')
                abi = ['--set-os-abi','linux']
                path = ['--set-rpath','$ORIGIN/libs']
                for order in [abi+path,path+abi]:
                    dest.write_bytes(b'sentinel')
                    dest.chmod(0o640)
                    args = (['--force-rpath'] if mode == 'force' else []) + order
                    run([sdk/'lean','--run',driver,*args,'--output',dest,src],proof,[lower])
                    assert h(dest) == sha and dest.stat().st_mode & 0o777 == 0o640
                    assert h(src) == 'abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70'
        print('Verified Main, ComputedStage, allocator equality, four flagFile publications and eight literal Main calls.')
if __name__=='__main__': main()
