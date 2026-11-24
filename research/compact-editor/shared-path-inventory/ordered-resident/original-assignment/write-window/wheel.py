"""Check both captured operations of the same repaired versioned wheel and both package constructors."""
from pathlib import Path
from importlib.metadata import version
from hashlib import sha256
import os, platform, runpy, shutil, subprocess, sys
from zipfile import ZipFile
here=Path(__file__).resolve().parent
w,proofs=map(Path,sys.argv[1:]); fix=w/'wheel';fix.mkdir()
repo=Path(subprocess.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
fixtures=runpy.run_path(str(repo/'research/compact-editor/version-interface/source-domain/wheels.py'))
assert version('auditwheel')=='6.8.2'
wheel,donor=fixtures['make'](fix,False,False)
tools=fix/'tools';tools.mkdir(); wrapper=tools/'patchelf'
wrapper.write_text('''#!/bin/sh
case "$1" in
  --set-soname) part=provider ;;
  --replace-needed) part=importer ;;
  *) exec "$EDITOR" "$@" ;;
esac
for file do :; done
cp "$file" "$CAPTURE/$part.src"
printf '%s\\n' "$@" > "$CAPTURE/$part.args"
exec "$EDITOR" "$@"
''')
wrapper.chmod(0o755)
def run(args,**kw):return subprocess.run(args,check=True,text=True,capture_output=True,**kw)
env=os.environ|dict(PATH=str(tools)+':'+os.defpath,EDITOR=str(w/'trial'),CAPTURE=str(fix))
run([sys.executable,'-m','auditwheel','repair','--plat','manylinux_2_39_'+platform.machine(),'-w',fix/'dist',wheel],env=env)
with ZipFile(next((fix/'dist').glob('*.whl'))) as archive:archive.extractall(fix/'moved')
prov=(fix/'provider.args').read_text().splitlines(); imp=(fix/'importer.args').read_text().splitlines()
assert prov==['--set-soname',imp[2],'--remove-rpath',prov[-1]]
assert imp[:2]==['--replace-needed',fixtures['OLD']] and imp[3:5]==['--force-rpath','--set-rpath']
graft=fix/'moved/relocprobe.libs'/imp[2]; engine=fix/'moved/relocprobe/engine.so'
for role,argv,peek,first,final in [
    ('provider',prov,'--print-soname',prov[:2],graft),
    ('importer',imp,'--print-rpath',imp[3:6],engine)]:
    src=fix/(role+'.src');out=fix/(role+'.out')
    old=run([w/'selected',peek,src]).stdout
    run([w/'trial',*first,'--output',fix/(role+'.mid'),src])
    for native in [w/'selected',w/'trial']:
        for printed in [False,True]:
            shutil.copyfile(src,out)
            read=run([native,*([peek] if printed else []),*argv[:-1],out])
            assert read.stdout==(old if printed else '') and not read.stderr and out.read_bytes()==final.read_bytes()
    print(role,argv[:-1],sha256(src.read_bytes()).hexdigest(),sha256(final.read_bytes()).hexdigest())
assert imp[2] in run(['readelf','-dW',engine]).stdout and imp[2] in run(['readelf','-VW',engine]).stdout
assert run([w/'trial','--print-rpath',engine]).stdout.strip()==imp[5]
assert run([w/'trial','--print-soname',graft]).stdout.strip()==imp[2]
donor.rename(fix/'old-provider-away')
assert fixtures['BASE']['load'](fix/'moved').stdout=='73\n'
graft.rename(fix/'new-provider-away')
lost=fixtures['BASE']['load'](fix/'moved');assert lost.returncode and imp[2] in lost.stderr
print(run(['lake','env','lean','-DwarningAsError=true',here/'WheelPair.lean'],cwd=proofs,
          env=os.environ|dict(WHEEL_PAIR=str(fix))).stdout,end='')
