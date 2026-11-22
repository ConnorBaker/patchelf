"""Recompile the replacements over authenticated prepared 92d research/product imports."""
import argparse, gzip, hashlib, json, os, runpy, shutil, subprocess, tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
repo=next(p for p in here.parents if (p/'research/current-plan.json').is_file())
digest=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
a=argparse.ArgumentParser()
a.add_argument('sdk',type=Path)
a.add_argument('tiers',type=Path,nargs='+')
a.add_argument('--case',nargs=3,metavar=('SOURCE','REQUEST','OUTPUT'))
a.add_argument('--symbols',choices=['common','keyed'])
a.add_argument('--word',type=Path,help='run exact three source controls from the watched original')
args=a.parse_args()
sdk=args.sdk.resolve()
symbols=here/'symbols'
keyed=symbols/'role-indexed'
packet=keyed if args.symbols=='keyed' else symbols if args.symbols else here
record=json.loads(gzip.decompress((packet/'bindings.json.gz').read_bytes()))
assert digest(sdk/'lean')==record['sdk']
with tempfile.TemporaryDirectory(prefix='elected-role-') as tmp:
    work=Path(tmp)
    env=os.environ|{'PATH':f"{sdk}:{os.environ['PATH']}",'LEAN_PATH':str(work)}
    def run(*argv): subprocess.run(argv,cwd=work,env=env,check=True)
    order=['Patchelf.Elf.PathRoleRequest','RoleElection','SourceNames','RoleSites']
    if args.symbols:
        extra=['DecodeCore','Refinement','SymbolIndices']
        if args.symbols=='keyed':extra.append('Roster')
        extra.append('SymbolShape')
        if args.symbols=='keyed':extra.append('Referents')
        extra.append('SymbolRoles');order.extend(extra)
        for n in extra:
            f=n+'.lean';shutil.copyfile(next(q for q in (symbols/f,keyed/f) if q.is_file()),work/f)
        if args.symbols=='keyed':run('patch','--quiet','-p0','-i',keyed/'sites.patch')
    order+=['ActualRoles','CleanCase']
    new=set(order)
    modules=record['modules']
    for n,v in modules.items():
        leaf=Path(*n.split('.')).with_suffix('.lean'); dst=work/leaf;dst.parent.mkdir(exist_ok=True,parents=True)
        if n in new:continue
        for ext,h in {'.lean':v['source'],**v['facets']}.items():
            p=next((t/leaf.with_suffix(ext) for t in args.tiers if (t/leaf.with_suffix(ext)).is_file() and digest(t/leaf.with_suffix(ext))==h),None)
            assert p,(n,ext)
            dst.with_suffix(ext).symlink_to(p.resolve())
    for n in order:
        leaf=Path(*n.split('.')).with_suffix('.lean');dest=work/leaf;dest.parent.mkdir(exist_ok=True,parents=True)
        if n.startswith('Patchelf.'):
            dest.write_bytes(subprocess.check_output(['git','-C',repo,'show',f'92d3438f4:lean/{leaf}']))
        elif n in ['ActualRoles','CleanCase']:
            p=next(t/leaf for t in args.tiers if (t/leaf).is_file())
            shutil.copyfile(p,dest)
            if n=='ActualRoles':
                run('patch','--quiet','-p0','-i',here/'actual-roles.patch')
                if args.symbols:run('patch','--quiet','-p0','-i',symbols/'reopen.patch')
        elif not dest.is_file():shutil.copyfile(here/leaf,dest)
        assert digest(dest)==modules[n]['source'],n
        run(sdk/'lean','-DwarningAsError=true','-o',leaf.with_suffix('.olean'),leaf)
        assert digest(dest.with_suffix('.olean'))==modules[n]['facets']['.olean'],n
    for name in ['Controls','Run']:shutil.copyfile(here/f'{name}.lean',work/f'{name}.lean')
    run(sdk/'lean','--run','Controls.lean')
    if args.case:
        f,raw,out=args.case;run(sdk/'lean','--run','Run.lean',Path(f).resolve(),raw,Path(out).resolve())
    if args.word:
        wants=runpy.run_path(str(symbols/'cases.py'))['inputs'](args.word)
        if args.symbols=='keyed':
            shutil.copyfile(keyed/'SymbolControls.lean',work/'SymbolControls.lean')
            run(sdk/'lean','--run','SymbolControls.lean',args.word.resolve())
        for name,bs,h in wants:
            entry=work/name;out=work/(name+'.out');entry.write_bytes(bs)
            r=subprocess.run([sdk/'lean','--run','Run.lean',entry,'$ORIGIN/../lib/long-directory-name',out],cwd=work,env=env,check=True,text=True,capture_output=True)
            print(name,r.stdout.strip())
            if args.symbols=='common' and name!='word':
                reason='projected symbol ordinal outside original name table' if name=='count6' else 'elected name bytes through NUL'
                assert not out.exists() and r.stdout.strip()=='refused '+reason
            else:assert digest(out)==h
