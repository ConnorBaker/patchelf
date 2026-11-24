"""Compare the two source constructors inside the original released proof driver."""
import argparse
import os
from pathlib import Path
import runpy
import subprocess as sp
import sys
import tempfile

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
base = runpy.run_path(str(here.parent/'replay.py'))
repo = base['repo']
selected = '7088f4f21b3d8bd15f540ae855eb7881fc45392e'

def patch(root, direct):
    files = [root/(n+'.lean') for n in ['Roster','Complete','Slot','Projected','Original','SourceFile']]
    widths = lambda: [len(f.read_bytes().splitlines()) for f in files]
    initial = widths()
    assert initial == [112,101,213,61,73,92], initial
    for f in files[:3]:
        f.write_bytes(sp.check_output(['git','show',selected+':editor/proofs/'+f.name],cwd=repo))
    sp.run(['patch','--batch','--fuzz=0','-p0','-i',here/('direct.patch' if direct else 'shared.patch')],cwd=root,check=True)
    actual = widths()
    assert actual == ([97,101,211,54,73,92] if direct else [108,99,208,45,76,91]), actual
    return sum(actual)-sum(initial)

def replay(work,batteries,direct):
    base['replay'](work,batteries,False,lambda root:patch(root,direct))
    package_source=next(p/'query-locality/package.py' for p in here.parents if (p/'query-locality/package.py').exists())
    build=runpy.run_path(str(package_source))
    folder=work/'fit'; folder.mkdir()
    editor=work/'editor'; exe=editor/'.lake/build/bin/patchelf'
    for name,req,src,expected,_ in build['sources'](folder):
        (folder/(name+'-request')).write_text(req)
        (folder/(name+'-wanted')).write_bytes(expected)
        for flags in ([],['--print-rpath']):
            out=folder/(name+'-out.so')
            answer=sp.run([exe,*flags,'--set-rpath',req,'--output',out,src],capture_output=True,check=True)
            assert answer.stdout == ((build['fit'].OLD+'\n').encode() if flags else b'')
            assert out.read_bytes()==expected and build['fit'].guest(out)==(29,36)
    proof=work/'proof'
    env=dict(os.environ,ROLE_EVIDENCE=str(work),LEAN_PATH=os.pathsep.join(map(str,[proof,editor/'.lake/build/lib/lean',batteries/'.lake/build/lib/lean'])))
    (proof/'Both.lean').write_bytes((here/'Both.lean').read_bytes())
    sp.run(['lean','-DwarningAsError=true','Both.lean'],cwd=proof,env=env,check=True)

if __name__ == '__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--direct',action='store_true')
    a.add_argument('--batteries',type=Path,default=repo/'editor/proofs/.lake/packages/batteries')
    opts=a.parse_args()
    with tempfile.TemporaryDirectory(prefix='elf-role-values-') as tmp:
        replay(Path(tmp),opts.batteries.resolve(),opts.direct)
