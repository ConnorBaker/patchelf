"""Build both original-file guarantees against the real source-first ordinary editor."""
import argparse
import hashlib
import json
import os
import runpy
import shutil
import subprocess as sp
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
OPER, RES = HERE.parent, HERE.parent.parent
REPO = next(p for p in HERE.parents if (p / 'editor/proofs').is_dir())
REL = '7088f4f21b3d8bd15f540ae855eb7881fc45392e'
NATIVE = 'c15ae385a603f1bf179b7bdc6828debe4f9aa861fe1cd987949ead7517999de1'
FIT = REPO / 'research/compact-editor/needed-listing/named-path/release'


def run(*argv, **kw):
    return sp.run(argv, check=True, **kw)


def materialize(work):
    run('tar', '-x', '-C', work, input=sp.check_output(['git','-C', REPO,'archive',REL,'editor']))
    ed = work / 'editor'
    proof = ed / 'proofs'
    def patch(cwd, path, *args):
        run('patch', '-s', '--batch', '--fuzz=0', '-i', path, *args, cwd=cwd)
    for p in (RES/'geometry/reader.patch', RES/'geometry/word.patch', OPER/'reader.patch'):
        patch(ed, p, '-p0')
    for module in ['Winner','Resident','Finish','Projected','File']:
        shutil.copyfile(RES/(module+'.lean'), proof/(module+'.lean'))
    patch(proof, RES/'io.patch', '-p0')
    patch(proof, FIT/'reference-acquisition/resident.patch', 'Projected.lean')
    for folder, names in [(RES/'geometry','Original Rows Changed Geometry Map Support'),
                          (OPER, 'SourceFile DynamicMapped NumericSource MappedOperands MappedVersions CheckTrace Run')]:
        for n in names.split():
            shutil.copyfile(folder/(n+'.lean'), proof/(n+'.lean'))
    shutil.copyfile(RES.parents[2]/'object-frame/marker/View.lean', proof/'View.lean')
    vs = RES/'version-sites'
    alternate = work/'version/editor/Editor'; alternate.mkdir(parents=True)
    shutil.copyfile(ed/'Editor/Versions.lean', alternate/'Versions.lean')
    patch(work/'version', vs/'staged.patch', '-p1')
    for name in ['After','Evaluation','Optic','Sites','Compat','SourceValues']:
        shutil.copyfile(vs/(name+'.lean'),work/'version'/(name+'.lean'))
    runpy.run_path(str(vs/'materialize.py'))['direct'](work/'version',proof)
    (proof/'SourceValues.lean').unlink()
    text = (vs/'After.lean').read_text().replace('import Editor.Versions','import VersionSurface')
    text = text.replace('Header Versions','Header VersionSurface').replace('Editor.Versions.','Editor.VersionSurface.')
    text = text.replace('import Legacy','import Editor.Versions').replace('Editor.LegacyVersions.','Editor.Versions.')
    (proof/'After.lean').write_text(text)
    patch(work, HERE/'assignment.patch','-p1')
    audit=proof/'Audit.lean'; text=audit.read_text(); assert text.count('``Fit.qualify]')==1
    audit.write_text('import SourceFile\n'+text.replace('``Fit.qualify]', '``Fit.qualify, ``Resident.sourceFile]'))
    config=proof/'lakefile.toml'; txt=config.read_text()
    modules=sorted(f.stem for f in proof.glob('*.lean') if f.stem not in ('Run','CheckTrace'))
    config.write_text(txt[:txt.index('roots = ')]+'roots = '+json.dumps(modules)+'\n')
    return ed


def fallbacks(installed, tool):
    b=runpy.run_path(str(RES/'build.py'))
    source=installed/'independent.so'
    _,(path,old,_),pool,_=b['inspect'](source)
    new=b'libvalue.so'; long=b'long-unrecorded-dependency-name.so'
    assert long+b'\0' not in pool
    lib=installed/os.fsdecode(path).removeprefix('$ORIGIN/')
    shutil.copyfile(lib/os.fsdecode(new),lib/os.fsdecode(long))
    for tag,src,options,stdout,want in [
        ('grown',source,['--replace-needed',old,long],b'',long),
        ('retag',installed/'grown',['--print-needed','--force-rpath','--set-rpath',path],long+b'\n',long),
        ('saved',source,['--no-clobber-old-sections','--replace-needed',old,new],b'',new),
        ('shrunk',installed/'saved',['--print-rpath','--shrink-rpath'],path+b'\n',new)]:
        out=installed/tag
        assert run(tool,*options,'--output',out,src,capture_output=True).stdout==stdout
        assert run(tool,'--print-rpath','--print-needed',out,capture_output=True).stdout==path+b'\n'+want+b'\n'
        assert b['values'](out)==(43,127)


def replay(work):
    ed=materialize(work); proof=ed/'proofs'
    run('lake','build','patchelf',cwd=ed)
    tool=ed/'.lake/build/bin/patchelf'
    assert hashlib.sha256(tool.read_bytes()).hexdigest()==NATIVE
    run('lake','build','+Audit:olean',cwd=proof)
    run('lake','env','leanchecker','--fresh','Audit',cwd=proof)
    run(sys.executable,'-B',FIT/'fitting.py',ed)
    packages=work/'providers'; packages.mkdir()
    run(sys.executable,'-B',RES/'build.py',packages,tool)
    fallbacks(packages/'installed',tool)
    if os.environ.get('PATCHELF_CPP'):
        sys.path.insert(0,str(ed/'tests'))
        import comparison
        stores=work/'stores'; stores.mkdir(); comparison.libraries(stores)
        comparison.store_hashes(Path(os.environ['PATCHELF_CPP']),tool,stores,None)
    fixture=work/'elf'; fixture.mkdir()
    list(runpy.run_path(str(RES/'independent.py'))['prepare'](fixture))
    for name in ('CheckTrace','Run'):
        cmd=['lake','env','lean','-DwarningAsError=true','-DmaxHeartbeats=1500000']
        if name=='CheckTrace':cmd+=['-o',proof/'.lake/build/lib/lean/CheckTrace.olean']
        run(*cmd,name+'.lean',cwd=proof,env=dict(os.environ,PKG_LAW_INPUTS=str(fixture)))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--materialize',type=Path)
    opts=p.parse_args()
    os.environ.pop('LEAN_PATH',None)
    if opts.materialize:materialize(opts.materialize.resolve())
    else:
        with TemporaryDirectory(prefix='elf-resident-first-') as stage:replay(Path(stage))
