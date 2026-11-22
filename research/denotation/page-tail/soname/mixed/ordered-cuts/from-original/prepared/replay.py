"""Rebuild the source proof against an authenticated 92d normal product. No native rebuild."""
import argparse,gzip,json,os,runpy,shutil,subprocess,tempfile
from pathlib import Path
from bind import sha,collect
HERE=Path(__file__).resolve().parent
BASE=HERE.parent
Q=BASE.parent
REPO=next(p for p in HERE.parents if (p/'research/current-plan.json').is_file())
PRODUCT='92d3438f49baacc790ba956b413263961a70aa20'
NORMAL=Q/'normal-native-92d3438f4/main.json.gz'
def build(sdk,donor,packet,tmp):
    expected=json.loads(gzip.decompress((packet/'bindings.json.gz').read_bytes()))
    g=expected['modules']
    assert sha(NORMAL)==expected['normal'] and sha(sdk/'lean')==expected['sdk']
    base=json.loads(gzip.decompress(NORMAL.read_bytes()))['modules']
    research,product=tmp/'proof',tmp/'product'
    runpy.run_path(str(BASE/'finish/materialize.py'))['materialize'](research)
    subprocess.run(['patch','--quiet','-p0','-i',HERE/'moved-caller.patch'],cwd=research,check=True)
    if (packet/'reuse-valid.patch').exists():
        subprocess.run(['patch','--quiet','-p0','-i',packet/'reuse-valid.patch'],cwd=research,check=True)
    if 'RoleSites' in g:
        shutil.copyfile(HERE/'ActualRoles.lean',research/'ActualRoles.lean')
        subprocess.run(['patch','--quiet','-p0','-i',HERE/'role-names/actual-roles.patch'],cwd=research,check=True)
    env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':f'{research}:{product}'}
    def run(args,cwd=research):
        return subprocess.run(args,cwd=cwd,env=env,check=True)
    visited=set()
    def check(n):
        if n in visited:return
        visited.add(n)
        v=g[n];f=Path(*n.split('.')).with_suffix('.lean')
        pkg=n in base or n.startswith('Patchelf.')
        home=product if pkg else research
        src=home/f;src.parent.mkdir(parents=True,exist_ok=True)
        if n in base:
            old=donor/f
            for ext in ['.lean',*v['facets']]:
                p=old.with_suffix(ext);h=v['source'] if ext=='.lean' else v['facets'][ext]
                assert sha(p)==h,(n,ext)
                target=src.with_suffix(ext)
                if home.stat().st_dev==p.stat().st_dev:os.link(p.resolve(),target)
                else:shutil.copyfile(p,target)
        else:
            if pkg:
                src.write_bytes(subprocess.check_output(['git','-C',REPO,'show',f'{PRODUCT}:lean/{f}']))
            else:
                opts=[src,*[folder/f for folder in (packet,HERE,BASE,BASE/'typed',BASE/'finish',HERE/'role-names',Q/'unforced-public',Q/'cut-read')]]
                match=next((p for p in opts if p.is_file() and sha(p)==v['source']),None)
                assert match,(n,v['source'])
                if match!=src:shutil.copyfile(match,src)
            assert sha(src)==v['source'],n
        for child in v['direct']:check(child)
        if n not in base:
            run([sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f],home)
            assert all(sha(src.with_suffix(x))==h for x,h in v['facets'].items()),n
    for root in expected['roots']:check(root)
    found=collect(list(expected['roots']),[research,product],sdk,NORMAL)
    assert found==expected
    for root in ['Prepared','ReachedCommit','PublicMain']:
        if root in g:run([sdk/'leanchecker',root])
    # The executable probe and the shipping CLI both export main. Audit each root in its true environment.
    audits=[('Cases',['PreparedCase','ReachedCommit'])]
    if 'PublicMain' in g:audits.append(('Main',['PublicMain']))
    for label,roots in audits:
        audit=(research/'AuditTemplate').read_text().replace('import WinnerCase','\n'.join('import '+root for root in roots))
        name='Audit'+label+'.lean'
        (research/name).write_text(audit)
        run([sdk/'lean','-DwarningAsError=true',name])
    return research,env
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('sdk',type=Path);parser.add_argument('donor',type=Path)
    parser.add_argument('--final',action='store_true')
    parser.add_argument('--case',nargs=3,metavar=('SOURCE','REQUEST','OUTPUT'))
    a=parser.parse_args()
    packet=BASE/'registered-winner' if a.final else HERE
    with tempfile.TemporaryDirectory(prefix='source-runpath-') as t:
        upper,env=build(a.sdk.resolve(),a.donor.resolve(),packet,Path(t))
        if a.case:
            source,raw,dest=a.case
            subprocess.run([a.sdk.resolve()/'lean','--run','PreparedCase.lean',Path(source).resolve(),raw,Path(dest).resolve()],env=env,cwd=upper,check=True)
