"""Replay selected ELF64 AArch64 controls. Requires the production build and its coherent RelocationResources research imports."""
from pathlib import Path
import argparse, hashlib, json, os, subprocess, sys, struct
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def run(argv, env=None):
    return subprocess.run(list(map(str,argv)),env=env,text=True,check=True,capture_output=True)
p=argparse.ArgumentParser(description=__doc__)
for key in ('lean','production','research-imports','out'):
    p.add_argument('--'+key,required=True)
a=p.parse_args()
home=Path(__file__).resolve().parent
out=Path(a.out).resolve()
out.mkdir(exist_ok=False)
r=Path(a.production).resolve()
lean=Path(a.lean).resolve()
exe=r/'.lake/build/bin/patchelf'
env=os.environ|{'LEAN_PATH':':'.join([a.research_imports,str(r/'.lake/build/lib/lean'),str(r/'.lake/packages/Cli/.lake/build/lib/lean')])}
src=Path('/usr/bin/true')
run([sys.executable,home/'geometry.py','--lean',lean,'--production',r,'--out',out/'geometry'])
run([sys.executable,home/'edges.py',src,out])
run([sys.executable,home/'prepare.py',src,out/'alias'])
report={'commit':run(['git','-C',r,'rev-parse','HEAD']).stdout.strip(),'binary':sha(exe),'source':sha(src),
        'geometry':sha(out/'geometry/geometry.json'),'scripts':{file:sha(home/file) for file in ('replay.py','CaseProbe.lean','ReadRoles.lean','prepare.py','edges.py','geometry.py')},'cases':{}}
for is_alias,name in [(True,'alias'),(False,'absent.elf')]:
    file=out/name
    dst=out/(name+'.out')
    src_sha=sha(file)
    debug=run([exe,'--debug','--set-rpath','$ORIGIN/lib','--output',dst,file]).stderr.splitlines()
    assert sha(file)==src_sha and src_sha!=sha(dst)
    assert run([exe,'--print-rpath',dst]).stdout=='$ORIGIN/lib\n'
    trace=run([lean,'--run',home/'CaseProbe.lean',file,dst],env).stdout.splitlines()
    assert trace[-1]=='actual comparator accepted'
    assert trace[0]==('raw-equals-public=true' if is_alias else 'raw-error=rounded LOAD collision')
    assert any('class-indexed DYNAMIC' in x for x in debug)==is_alias
    assert ('(23, 130591, 24, 65055, 65055, false, false)' if is_alias else '(7, 2688, 600, 2688, 2688, true, false)') in trace
    if is_alias:
        assert file.read_bytes()[65055:65079]==dst.read_bytes()[65055:65079]==bytes(24)
    else:
        b=file.read_bytes();ph,=struct.unpack_from('<Q',b,32);stride,n=struct.unpack_from('<HH',b,54)
        assert (1,4,2704,2704,2704,0,0,1) in [struct.unpack_from('<II6Q',b,ph+i*stride) for i in range(n)]
    report['cases'][name]={'source':src_sha,'target':sha(dst),'sizes':[file.stat().st_size,dst.stat().st_size],
            'debug':[s.replace(str(out),'OUTPUT') for s in debug],'trace':trace}
(out/'receipt.json').write_text(json.dumps(report,indent=2)+'\n')
