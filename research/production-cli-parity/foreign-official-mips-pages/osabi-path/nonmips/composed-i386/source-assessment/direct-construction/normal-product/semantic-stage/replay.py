"""Check an already compiled candidate product and independently rebuild all 52 upper leaves."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
for name in ['repo','sdk','product']:
    parser.add_argument('--'+name, type=Path, required=True)
parser.add_argument('--old-product', type=Path, help='also kernel-check old all-input projection on 535')
args = parser.parse_args()
sdk,product,repo = (p.resolve() for p in (args.sdk,args.product,args.repo))
ledger=json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
lower='research/production-cli-parity/foreign-official-mips-pages/osabi-path/nonmips/composed-i386/source-assessment'
upper=lower+'/computed-writer/normal-construction'
pub=upper+'/literal-main'
def git(rev,path):
    return subprocess.check_output(['git','-C',repo,'show',rev+':'+path])
def sha(b):
    return hashlib.sha256(b).hexdigest()
def stem(root,name):
    return root/Path(*name.split('.'))
def invoke(cmd,root,env):
    return subprocess.check_output(cmd,cwd=root,env=env,text=True,stderr=subprocess.STDOUT)
def compile_module(n,root,env):
    leaf=n.replace('.','/')
    return invoke([sdk/'lean','-s','131072','-DwarningAsError=true','-o',leaf+'.olean',leaf+'.lean'],root,env)
def env_for(*roots):
    return {**os.environ,'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':os.pathsep.join(map(str,roots))}

final='f6645b382e4a20170597d276320fb18972cc3a0e'
for n,row in ledger.items():
    if not n.startswith(('Patchelf.','Cli.')):continue
    base=stem(product,n)
    src=base.with_suffix('.lean').read_bytes()
    assert sha(src)==row['source'],n
    if n.startswith('Patchelf.'):
        assert src==git(final,'lean/'+n.replace('.','/')+'.lean'),n
    for ext,h in {'.olean':row['artifact'],**row['facets']}.items():
        assert sha(base.with_suffix(ext).read_bytes())==h,(n,ext)
    deps=invoke([sdk/'lean','--deps',base.with_suffix('.lean')],product,env_for(product))
    direct={'.'.join(Path(x).relative_to(product).with_suffix('').parts)
            for x in deps.splitlines() if Path(x).is_relative_to(product)}
    assert direct==set(row['direct']),n

src=git('2b4b49d3','tests/no-rpath-prebuild/no-rpath-i386')
with tempfile.TemporaryDirectory(prefix='source-stage-replay-') as tmp:
    work=Path(tmp); upper_dir=work/'upper'; upper_dir.mkdir()
    with tarfile.open(fileobj=io.BytesIO(git('a2429c10c',upper+'/source.tar.gz')),mode='r:gz') as arc:
        arc.extractall(upper_dir,filter='data')
    routes=json.loads(git('54d3bfa48',pub+'/unchanged-routes.json'))
    fixture=work/'input';fixture.write_bytes(src)
    env=env_for(upper_dir,product)
    env.update(I386_INPUT=str(fixture),I386_DEST=str(work/'out'),I386_SOURCE=str(fixture),I386_OUTPUT=str(work))
    done=set()
    def rebuild(n):
        if n.startswith(('Patchelf.','Cli.')) or n in done:return
        for k in ledger[n]['direct']:rebuild(k)
        f=n+'.lean'; dest=upper_dir/f
        if not dest.exists():
            if n=='GroupedConstruction': b=(here/'package-set'/f).read_bytes()
            elif f in routes: b=git(routes[f]['rev'],routes[f]['path'])
            else:b=git('54d3bfa48',pub+'/source/'+f)
            dest.write_bytes(b)
        assert sha(dest.read_bytes())==ledger[n]['source'],n
        compile_module(n,upper_dir,env)
        assert sha(dest.with_suffix('.olean').read_bytes())==ledger[n]['artifact'],n
        done.add(n)
    rebuild('GroupedConstruction')
    for n in ['Patchelf.Main','Patchelf.Elf.SourceInsertion.ConstructedPath','Qualified','GroupedConstruction']:
        invoke([sdk/'leanchecker',n],upper_dir,env)
    (upper_dir/'GroupedCases.lean').write_bytes(git('54d3bfa48',pub+'/source/GroupedCases.lean'))
    assert invoke([sdk/'lean','-DwarningAsError=true','GroupedCases.lean'],upper_dir,env)==(here/'command.log').read_text()
    assert invoke([sdk/'lean','-DwarningAsError=true','QualifiedCases.lean'],upper_dir,env)==(here/'qualified.log').read_text()
    for tag,base,leaf in [('new',product,'NewProjection'),('old',args.old_product,'OldProjection')]:
        if base is None:continue
        t=work/tag;t.mkdir();e=env_for(t,base.resolve())
        for n in ['StageData',leaf]:
            (t/(n+'.lean')).write_bytes((here/(n+'.lean')).read_bytes());compile_module(n,t,e)
        invoke([sdk/'leanchecker',leaf],t,e)
    print('Checked 141 normal modules, 52 additional proof modules, 8 literal writes and 17 source controls.')
