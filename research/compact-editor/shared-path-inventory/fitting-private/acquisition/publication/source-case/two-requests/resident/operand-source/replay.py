"""Build the actual command, 25 proof roots and joined original-file construction."""
import argparse, hashlib, json, os, runpy, shutil, subprocess, sys, tempfile
from pathlib import Path
sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
res = here.parent
geo, vers = res/'geometry', res/'version-sites'
repo = next(p for p in here.parents if (p/'editor/proofs').is_dir())
release = '4d139b33c6c0ae8bd543bc525159c6a215110969'
sys.path.insert(0, str(res))
from build import make
from data import quote
independent = runpy.run_path(str(res/'independent.py'))
def run(argv, **kw):
    return subprocess.run(argv, check=True, **kw)
def replay(w, batteries, returns, compare=None):
    for name,wanted in json.loads((here/'inputs.json').read_text()).items():
        assert hashlib.sha256((repo/name).read_bytes()).hexdigest()==wanted,name
    archive=run(['git','-C',repo,'archive',release,'editor'],capture_output=True).stdout
    run(['tar','-x'],cwd=w,input=archive)
    ed=w/'editor'
    for patch in [geo/'reader.patch',geo/'word.patch',here/'reader.patch']:
        run(['patch','--batch','--fuzz=0','-p0','-i',patch],cwd=ed)
    run(['lake','build','patchelf'],cwd=ed)
    exe=ed/'.lake/build/bin/patchelf'
    print('native',hashlib.sha256(exe.read_bytes()).hexdigest(),flush=True)
    independent['check'](exe)
    inplace=w/'in-place'; inplace.mkdir()
    runpy.run_path(str(here/'inplace.py'))['compare'](inplace,exe)
    root=w/'proof'; root.mkdir()
    for path in (ed/'proofs').glob('*.lean'):shutil.copy2(path,root/path.name)
    for name in ['Resident','Winner','Finish','Projected','File']:shutil.copy2(res/(name+'.lean'),root)
    for path in [*geo.glob('*.lean'),*here.glob('*.lean')]:shutil.copy2(path,root/path.name)
    run(['patch','--fuzz=0','-p0','-i',res/'io.patch'],cwd=root)
    for name in ['Optic','Sites','Evaluation','Compat','After']:
        s=(vers/(name+'.lean')).read_text().replace('import Editor.Versions','import VersionSurface')
        s=s.replace('Header Versions','Header VersionSurface').replace('Editor.Versions.','Editor.VersionSurface.')
        s=s.replace('import Legacy','import Editor.Versions').replace('Editor.LegacyVersions.','Editor.Versions.')
        (root/(name+'.lean')).write_text(s)
    staged=w/'staged'; (staged/'editor/Editor').mkdir(parents=True)
    shutil.copy2(ed/'Editor/Versions.lean',staged/'editor/Editor/Versions.lean')
    run(['patch','--fuzz=0','-p1','-i',vers/'staged.patch'],cwd=staged)
    (root/'VersionSurface.lean').write_text((staged/'editor/Editor/Versions.lean').read_text().replace('Editor.Versions','Editor.VersionSurface'))
    shutil.copy2(res.parents[2]/'object-frame/marker/View.lean',root)
    make(w,exe); quote(w); shutil.copy2(w/'Fixture.lean',root)
    finite=(res/'Finite.lean').read_text().replace('import Case','import SourceFile').replace('certificate ','sourceFile ')
    (root/'Finite.lean').write_text(finite)
    if returns:run(['patch','--fuzz=0','-p0','-i',here/'return-writes.patch'],cwd=root)
    (root/'Joined.lean').write_text('import Audit\nimport Finite\nimport CheckTrace\n#print axioms Resident.sourceFile\n#print axioms Resident.packageFile\n')
    shutil.copytree(ed/'.lake/build/lib/lean',root,dirs_exist_ok=True,copy_function=os.link)
    for source in (ed/'Editor').rglob('*.lean'):
        rel=source.relative_to(ed)
        if not (root/rel.with_suffix('.olean')).exists():
            (root/rel.parent).mkdir(exist_ok=True,parents=True)
            shutil.copy2(source,root/rel)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[root,ed/'.lake/build/lib/lean',batteries/'.lake/build/lib/lean'])))
    assert run(['git','-C',batteries,'rev-parse','HEAD'],capture_output=True,text=True).stdout.strip()==json.loads((ed/'proofs/lake-manifest.json').read_text())['packages'][0]['rev']
    done=set()
    def build(name):
        if name in done:return
        f=root/(name.replace('.','/')+'.lean')
        if not f.exists():return
        for line in f.read_text().splitlines():
            if line.startswith('import '):
                for dep in line.split()[1:]:build(dep)
        run(['lean','-DwarningAsError=true','-DmaxHeartbeats=1500000','-o',f.with_suffix('.olean').relative_to(root),f.relative_to(root)],cwd=root,env=env)
        done.add(name)
    delta = compare(root) if compare else 0
    build('Joined')
    lines=lambda files:sum(len(f.read_bytes().splitlines()) for f in files)
    product=lines([ed/'Main.lean',*(ed/'Editor').rglob('*.lean')])
    retained=[root/(n+'.lean') for n in done if '.' not in n and n not in {'Joined','Audit','Fixture','CheckTrace'}]
    total=product+lines(retained)
    assert (product,total)==(4576,(7081 if returns else 7076)+delta)
    print('product and registered source closure',product,total,flush=True)
    run(['leanchecker','--fresh','Joined'],cwd=root,env=env)
    pkgs=w/'independent';pkgs.mkdir();list(independent['prepare'](pkgs))
    run(['lean','-DwarningAsError=true','Run.lean'],cwd=root,env=dict(env,PKG_LAW_INPUTS=str(pkgs)))
    if returns:
        for tag in ['bfd','bfd-stripped','gold','gold-stripped']:
            run([exe,'--replace-needed',independent['original_name'],independent['requested'],'--output',pkgs/(tag+'.out'),pkgs/(tag+'.so')])
        run(['lean','-DwarningAsError=true','Return.lean'],cwd=root,env=dict(env,PKG_LAW_INPUTS=str(pkgs)))
    print('compiled',sorted(done),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--batteries',type=Path,default=repo/'editor/proofs/.lake/packages/batteries')
    p.add_argument('--return-writes',action='store_true')
    args=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='patchelf-resident-source-') as stage:
        replay(Path(stage),args.batteries.resolve(),args.return_writes)
