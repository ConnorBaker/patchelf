"""Replay the changed f664 source closure, kernels, literal Main and the i386 package."""
import argparse, graphlib, gzip, hashlib, json, os, shutil, subprocess, sys, tempfile
from pathlib import Path

here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
for key in ['repo','parent','sdk','qemu','loader']:
    parser.add_argument('--'+key,type=Path,required=True)
args=parser.parse_args()
repo,parent,sdk,qemu,loader=(p.resolve() for p in [args.repo,args.parent,args.sdk,args.qemu,args.loader])
sha=lambda file:hashlib.sha256(file.read_bytes()).hexdigest()
rows=json.load(gzip.open(here/'bindings.json.gz'))
parent_path=str((here.parent.parent/'bindings.json.gz').relative_to(repo))
before=json.loads(gzip.decompress(subprocess.check_output(['git','-C',repo,'show','a69d7b5e2:'+parent_path])))
def git(rev,path):
    return subprocess.check_output(['git','-C',repo,'show',rev+':'+path])
with tempfile.TemporaryDirectory(prefix='i386-rel-only-') as tmp:
    root=Path(tmp);w=root/'work';w.mkdir();fix=root/'fixtures';fix.mkdir()
    env={**os.environ,'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':str(w)}
    def run(cmd,**kwargs):
        return subprocess.check_output(cmd,cwd=w,env=env,text=True,**kwargs)
    (root/'version').write_bytes(git('f6645b382','version'))
    changed=set()
    # The CLI and two source-insertion modules are the only proposed product changes.
    prefix=Path('Patchelf/Elf/SourceInsertion')
    for rel in [Path('Patchelf/CLI/Flags.lean'),prefix/'PairedRetention.lean']:
        (w/rel).parent.mkdir(parents=True,exist_ok=True);(w/rel).write_bytes(git('f6645b382','lean/'+str(rel)))
    subprocess.run(['patch','-p2','-i',here/'product.patch'],cwd=w,check=True,stdout=subprocess.DEVNULL)
    for name in graphlib.TopologicalSorter({k:r['direct'] for k,r in rows.items()}).static_order():
        rel=Path(*name.split('.'));src=(w/rel).with_suffix('.lean');obj=src.with_suffix('.olean')
        src.parent.mkdir(parents=True,exist_ok=True)
        local=here/'source'/src.name
        if not src.exists():
            if local.is_file():src.write_bytes(local.read_bytes())
            elif name=='GroupedConstruction':
                src.write_bytes(git('a69d7b5e2',str((here.parent.parent/'package-set'/src.name).relative_to(repo))))
            else:src.write_bytes((parent/rel).with_suffix('.lean').read_bytes())
        r=rows[name]
        assert sha(src)==r['source'],name
        if name not in before or before[name]['source']!=r['source'] or changed.intersection(r['direct']):
            changed.add(name);run([sdk/'lean','-s','131072','-DwarningAsError=true','-o',obj.relative_to(w),src.relative_to(w)])
        else:
            for ext in ['.olean',*before[name].get('facets',{})]:
                original=(parent/rel).with_suffix(ext)
                expect=before[name]['artifact'] if ext=='.olean' else before[name]['facets'][ext]
                assert sha(original)==expect,(name,ext)
                (w/rel).with_suffix(ext).symlink_to(original)
        assert sha(obj)==r['artifact'],name
        for ext,h in r['facets'].items():
            assert sha((w/rel).with_suffix(ext))==h,(name,ext)
        deps={}
        for line in run([sdk/'lean','--deps',src]).splitlines():
            imp=Path(line)
            if imp.is_relative_to(w):
                deps['.'.join(imp.relative_to(w).with_suffix('').parts)]=sha(imp)
        assert deps==r['direct'],name
    for src in ['PriorRel','OrdinaryCases','Read','DirectTest']:
        shutil.copyfile(here/'source'/(src+'.lean'),w/(src+'.lean'))
    run([sdk/'lean','-DwarningAsError=true','-o','PriorRel.olean','PriorRel.lean'])
    for n in ['PriorRel','Patchelf.Main','Patchelf.Elf.SourceInsertion.ConstructedPath','ImportAcquisition','Qualified','GroupedConstruction']:
        run([sdk/'leanchecker',n])
    common='research/production-cli-parity/foreign-official-mips-pages/osabi-path/nonmips/composed-i386/on-d9e9/retained-names/imports/combined/native/unversioned/'
    for name in ['app','libconsumer.so','libdep.so']:
        (fix/name).write_bytes(gzip.decompress(git('72240042d',common+name+'.gz')))
    (fix/'versioned').write_bytes(git('2b4b49d3','tests/no-rpath-prebuild/no-rpath-i386'))
    subprocess.run([sys.executable,here.parent/'absent.py'],cwd=fix,check=True)
    subprocess.run([sys.executable,here/'cases.py','--root',root,'--sdk',sdk,'--parent',parent,'--qemu',qemu,'--loader',loader],check=True)
    for name in ['public.json','guest.json','qualified.json']:
        assert json.loads((here/name).read_bytes())==json.loads((root/name).read_bytes()),name
    out=run([sdk/'lean','--run','Read.lean',fix/'absent.so',fix/'absent.so.true.false.12'])
    assert out==(here/'reading.log').read_text()
    print(f'{len(rows)} sources and facets, {len(changed)} fresh source-reverse modules, six kernels, 48 commands, 16 guests')
