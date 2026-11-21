"""Recover every selected Lean source and check the bound grouped Main construction."""
import argparse, concurrent.futures, gzip, hashlib, io, json, os, shutil, subprocess, tarfile, tempfile
from pathlib import Path

here=Path(__file__).resolve().parent
ap=argparse.ArgumentParser(description=__doc__)
for k in ('repo','sdk','cli'): ap.add_argument('--'+k,type=Path,required=True)
ap.add_argument('--f664',type=Path,help='coherent compiled parent to supply the 61 unaffected modules')
ap.add_argument('--joined',action='store_true',help='recover the 4bc joint Published single-qualifier command')
ap.add_argument('--candidate',type=Path,help='verify a previously compiled complete candidate instead of rebuilding')
args=ap.parse_args()
repo,sdk,cli=(p.resolve() for p in (args.repo,args.sdk,args.cli))
selected=here/'joined' if args.joined else here
def fixture(name):
    p=selected/name
    return p if p.is_file() else here/name
ledger=json.loads(gzip.decompress((selected/'bindings.json.gz').read_bytes()))
prefix='research/production-cli-parity/foreign-official-mips-pages/osabi-path/nonmips/composed-i386/source-assessment'
upper=prefix+'/computed-writer/normal-construction'; pub=upper+'/literal-main'
semantic=prefix+'/direct-construction/normal-product/semantic-stage'
baseline='f6645b382e4a20170597d276320fb18972cc3a0e'
if args.joined:baseline='4bc35930cc1f1eb8444ff2638968e3aff8b80a39'
def git(rev,file):return subprocess.check_output(['git','-C',repo,'show',rev+':'+file])
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def module(name):return Path(*name.split('.'))
def command(cmd,cwd,env):
    result=subprocess.run(cmd,cwd=cwd,env=env,capture_output=True,text=True)
    if result.returncode:raise RuntimeError((cmd,result.stdout,result.stderr))
    return result.stdout
def check(name,base,env):
    p=(base/module(name)).with_suffix('.lean');r=ledger[name]
    for ext,expected in {'.lean':r['source'],'.olean':r['artifact'],**r['facets']}.items():
        assert digest(p.with_suffix(ext))==expected,(name,ext)
    deps=command([sdk/'lean','--deps',p],base,env).splitlines()
    actual={'.'.join(Path(x).relative_to(base).with_suffix('').parts):digest(Path(x))
            for x in deps if Path(x).is_relative_to(base)}
    assert actual==r['direct'],name
routes=json.loads(git('54d3bfa48',pub+'/unchanged-routes.json'))
with tempfile.TemporaryDirectory(prefix='one-null-public-') as tmp:
    d=Path(tmp); base=d/'lean';base.mkdir()
    (d/'version').write_bytes(git(baseline,'version'))
    arc=tarfile.open(fileobj=io.BytesIO(git('a2429c10c',upper+'/source.tar.gz')),mode='r:gz')
    for n,r in ledger.items():
        p=(base/module(n)).with_suffix('.lean');p.parent.mkdir(parents=True,exist_ok=True)
        if n.startswith('Patchelf.'):data=git(baseline,'lean/'+p.relative_to(base).as_posix())
        elif n.startswith('Cli.'):data=(cli/p.relative_to(base)).read_bytes()
        elif n in ('RoomRoles','RoomCommand'):data=fixture(p.name).read_bytes()
        elif args.joined and n in ('ImportCommand','ImportReadings','ImportAcquisition'):
            data=git('02a10c7b7',semantic+'/unversioned-dso/relative-only/source/'+p.name)
        elif p.name in arc.getnames():data=arc.extractfile(p.name).read()
        elif n=='GroupedConstruction':data=git('1b1f7b164',semantic+'/package-set/'+p.name)
        elif p.name in routes:data=git(routes[p.name]['rev'],routes[p.name]['path'])
        else:data=git('54d3bfa48',pub+'/source/'+p.name)
        p.write_bytes(data)
    for name in ('product.patch','proof.patch'):
        subprocess.run(['patch','-p1','-i',selected/name],cwd=d,check=True,stdout=subprocess.DEVNULL)
    for n,r in ledger.items():assert digest((base/module(n)).with_suffix('.lean'))==r['source'],n
    env=dict(os.environ,LEAN_PATH=str(base),PATH=str(sdk)+':'+os.environ['PATH'])
    if args.candidate:
        base=args.candidate.resolve();env['LEAN_PATH']=str(base)
    else:
        changed={'Patchelf.Elf.ClassPlacement','Patchelf.Elf.ClassPathSlot','RoomRoles','RoomCommand'}
        while True:
            new=changed|{n for n,r in ledger.items() if changed & r['direct'].keys()}
            if new==changed:break
            changed=new
        todo=set(ledger)
        if args.f664:
            for n in todo-changed:
                r=ledger[n]
                for ext in ['.olean',*r['facets']]:
                    shutil.copy2((args.f664.resolve()/module(n)).with_suffix(ext),(base/module(n)).with_suffix(ext))
            todo=changed.copy()
        def compile(n):
            p=module(n).as_posix()
            for parent,value in ledger[n]['direct'].items():
                assert digest((base/module(parent)).with_suffix('.olean'))==value,(n,parent)
            command([sdk/'lean','-s','131072','-DwarningAsError=true','-o',p+'.olean',p+'.lean'],base,env)
            check(n,base,env)
        with concurrent.futures.ThreadPoolExecutor(6) as pool:
            while todo:
                ready=sorted(n for n in todo if not todo.intersection(ledger[n]['direct']))
                assert ready;list(pool.map(compile,ready));todo-=set(ready)
    for n in ledger:check(n,base,env)
    for n in ('Patchelf.Main','GroupedConstruction','RoomRoles','RoomCommand'):
        command([sdk/'leanchecker',n],base,env)
    (d/'base.elf').write_bytes(git('2b4b49d3','tests/no-rpath-prebuild/no-rpath-i386'))
    subprocess.run(['python3',here/'variants.py'],cwd=d,check=True)
    for name,log in [('Cases','cases'),('Negative','negative'),('ByteCases','route')]:
        shutil.copy2(fixture(name+'.lean'),d)
        got=command([sdk/'lean','-DwarningAsError=true',name+'.lean'],d,env)
        assert got==fixture(log+'.log').read_text(),(name,got)
    for p,h in json.loads((here/'outputs.json').read_text()).items():assert digest(d/p)==h,p
    print(f'Verified {len(ledger)} source/facet records, four kernel roots and six literal output files.')
