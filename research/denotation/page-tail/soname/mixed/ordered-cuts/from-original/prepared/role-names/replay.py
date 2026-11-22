"""Recompile the replacements over authenticated prepared 92d research/product imports."""
import argparse, gzip, hashlib, json, os, shutil, subprocess, tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
repo=next(p for p in here.parents if (p/'research/current-plan.json').is_file())
digest=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
a=argparse.ArgumentParser()
a.add_argument('sdk',type=Path)
a.add_argument('tiers',type=Path,nargs='+')
a.add_argument('--case',nargs=3,metavar=('SOURCE','REQUEST','OUTPUT'))
args=a.parse_args()
sdk=args.sdk.resolve()
record=json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
assert digest(sdk/'lean')==record['sdk']
with tempfile.TemporaryDirectory(prefix='elected-role-') as tmp:
    work=Path(tmp)
    env=os.environ|{'PATH':f"{sdk}:{os.environ['PATH']}",'LEAN_PATH':str(work)}
    def run(*argv): subprocess.run(argv,cwd=work,env=env,check=True)
    new={'Patchelf.Elf.PathRoleRequest','RoleElection','SourceNames','RoleSites','ActualRoles','CleanCase'}
    modules=record['modules']
    for n,v in modules.items():
        leaf=Path(*n.split('.')).with_suffix('.lean'); dst=work/leaf;dst.parent.mkdir(exist_ok=True,parents=True)
        if n in new:continue
        for ext,h in {'.lean':v['source'],**v['facets']}.items():
            p=next((t/leaf.with_suffix(ext) for t in args.tiers if (t/leaf.with_suffix(ext)).is_file() and digest(t/leaf.with_suffix(ext))==h),None)
            assert p,(n,ext)
            dst.with_suffix(ext).symlink_to(p.resolve())
    for n in ['Patchelf.Elf.PathRoleRequest','RoleElection','SourceNames','RoleSites','ActualRoles','CleanCase']:
        leaf=Path(*n.split('.')).with_suffix('.lean');dest=work/leaf;dest.parent.mkdir(exist_ok=True,parents=True)
        if n.startswith('Patchelf.'):
            dest.write_bytes(subprocess.check_output(['git','-C',repo,'show',f'92d3438f4:lean/{leaf}']))
        elif n in ['ActualRoles','CleanCase']:
            p=next(t/leaf for t in args.tiers if (t/leaf).is_file())
            shutil.copyfile(p,dest)
            if n=='ActualRoles':run('patch','--quiet','-p0','-i',here/'actual-roles.patch')
        else:shutil.copyfile(here/leaf,dest)
        assert digest(dest)==modules[n]['source'],n
        run(sdk/'lean','-DwarningAsError=true','-o',leaf.with_suffix('.olean'),leaf)
        assert digest(dest.with_suffix('.olean'))==modules[n]['facets']['.olean'],n
    for name in ['Controls','Run']:shutil.copyfile(here/f'{name}.lean',work/f'{name}.lean')
    run(sdk/'lean','--run','Controls.lean')
    if args.case:
        f,raw,out=args.case;run(sdk/'lean','--run','Run.lean',Path(f).resolve(),raw,Path(out).resolve())
