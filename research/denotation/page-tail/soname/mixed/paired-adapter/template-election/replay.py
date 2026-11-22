"""Verify the two real template implementations and positional commands on an authenticated fabc Main tier."""
from pathlib import Path
import argparse, gzip, hashlib, json, os, shutil, subprocess, tempfile
from public import public

HERE=Path(__file__).resolve().parent
REPO=next(p for p in HERE.parents if (p/'.git').exists())
ORIGINAL='fabc9946909fcef9f580669727a660fcfb23b0ac'
CANDIDATE='73d851871ee24fd0d74b8b9e0395b48f6556a48c'
SHARED=REPO/'research/production-cli-parity/add-rpath-composition/role-transfer/common-index/public/named-site/record-backed-roles/split-stop/shared-rows'
FACTOR=['Tactic/SpliceSimprocAttr','Tactic/SpliceSimproc','AdapterRoundtrip','ByteRoundtrip','OpAdapterPreservation','OpToElfFactor']
def git(*args):return subprocess.check_output(['git',*args],cwd=REPO)
def substem(m,ext):return Path(*m.split('.')).with_suffix(ext)
def sha(b):return hashlib.sha256(b).hexdigest()

def reenact(sdk,lower,tmp):
    if subprocess.run(['git','cat-file','-e',CANDIDATE+'^{commit}'],cwd=REPO).returncode:
        git('bundle','unbundle',str(HERE/'product.bundle'))
    assert git('rev-parse',CANDIDATE+'^').decode().strip()==ORIGINAL
    authority=json.load(gzip.open(SHARED/'normal-native-fabc99469/retained-bootstrap/bindings.json.gz'))['recorded_original_modules']
    g=json.load(gzip.open(SHARED/'bindings.json.gz'))['joined']
    fac=json.load(gzip.open(HERE/'supplementary.json.gz'))
    eq=tmp/'equation'
    eq.mkdir()
    (tmp/'version').write_bytes(git('show',ORIGINAL+':version'))
    for name,revision in [('lib',ORIGINAL),('candidate',CANDIDATE)]:
        tier=tmp/name;tier.mkdir()
        env=os.environ|{'LEAN_PATH':str(tier),'PATH':str(sdk)+':'+os.environ['PATH']}
        def run(args,cwd=tier,**kw):return subprocess.run(args,cwd=cwd,env=env,check=True,capture_output=True,text=True,**kw)
        def rebuild(m,src,expected=None):
            p=tier/substem(m,'.lean');p.parent.mkdir(parents=True,exist_ok=True)
            if p.exists():p.unlink()
            p.write_bytes(src)
            for ext in ['.olean','.olean.private','.olean.server','.ir']:
                p.with_suffix(ext).unlink(missing_ok=True)
            run([sdk/'lean','-DwarningAsError=true','-o',p.with_suffix('.olean').relative_to(tier),p.relative_to(tier)])
            if expected:
                assert sha(src)==expected['source'] and all(sha(p.with_suffix(ext).read_bytes())==h for ext,h in expected['facets'].items()),m
        for m,v in authority.items():
            for ext,h in [('.lean',v['source']),*v['facets'].items()]:
                p=lower/substem(m,ext)
                data=p.read_bytes();assert sha(data)==h,(m,ext)
                if ext=='.lean' and m.startswith('Patchelf.'):assert git('show',ORIGINAL+':lean/'+substem(m,ext).as_posix())==data
                target=tier/substem(m,ext);target.parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(p,target)
        def restore(m):
            rel=substem(m,'.lean').as_posix()
            rebuild(m,git('show',revision+':lean/'+rel),fac.get(name+'/'+rel))
        if name=='candidate':
            for m in ['Patchelf.Elf.Adapter.Template','Patchelf.Elf.DynamicEncode','Patchelf.Elf.Adapter']:restore(m)
            built=set();affected={'Patchelf.CLI'}
            def activate(m):
                if m in built:return
                for k in g[m]['direct']:activate(k)
                if m in affected or set(g[m]['direct'])&affected:
                    affected.add(m);restore(m)
                built.add(m)
            activate('Patchelf.Main')
        for f in FACTOR:restore('Patchelf.Elf.'+f.replace('/','.'))
        src=git('show',ORIGINAL+':lean/Patchelf/Elf/Adapter.lean').decode()
        first=src[src.index('def applyDynamic (e'):src.index('\ndef applyVersym')].replace('def applyDynamic','def previous')
        second=src[src.index('def toElfFile (template'):src.index('\nend Adapter')].replace('def toElfFile','def previousToElfFile').replace('(applyDynamic ','(previous ')
        (eq/'OldBody.lean').write_text('import Patchelf.Elf.Adapter\nopen Patchelf.Elf Patchelf.Elf.Adapter\nnamespace Comparison\n'+first+second+'\nend Comparison\n')
        env['LEAN_PATH']=str(eq)+os.pathsep+str(tier)
        run([sdk/'lean','-DwarningAsError=true','-o','OldBody.olean','OldBody.lean'],eq)
        test='Before' if name=='lib' else 'Equation'
        shutil.copyfile(HERE/(test+'.lean'),eq/(test+'.lean'))
        ax=run([sdk/'lean','-DwarningAsError=true','-o',test+'.olean',test+'.lean'],eq).stdout
        if name=='candidate':assert 'sorryAx' not in ax and 'Comparison.exactTemplate' in ax
        run([sdk/'leanchecker','--fresh',test],eq)
    w=tmp/'controls';w.mkdir()
    result=public(sdk,tmp/'lib',tmp/'candidate',HERE.parent.parent/'fixtures.tar.gz',w)
    assert result==json.loads((HERE/'public.json').read_text())
    for name in ['lib','candidate']:
        env['LEAN_PATH']=str(tmp/name)
        observed=run([sdk/'lean','--run',HERE/'Cases.lean',w/'duplicate'],w).stdout
        assert observed==(HERE/'cases.txt').read_text()
        for scope,imp in [('Adapter','Patchelf.Elf.Adapter'),('CLI','Patchelf.CLI'),('Main','Patchelf.Main'),('explicit','Patchelf.Main\nimport Patchelf.Elf.DynamicEncode')]:
            p=w/'Api.lean';p.write_text('import '+imp+'\n#check Patchelf.Elf.DynamicSection.assembleEntries\n')
            check=subprocess.run([sdk/'lean',p.name],cwd=w,env=env,capture_output=True,text=True)
            assert [check.returncode,check.stdout,check.stderr]==json.loads((HERE/'api.json').read_text())[name+scope]
    print('Both template laws, both factor proofs, external imports, six template interpretations and 24 ordinary invocations verified.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('sdk',type=Path);p.add_argument('flat',type=Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='dynamic-template-replay-') as t:reenact(a.sdk.resolve(),a.flat.resolve(),Path(t))
