"""Compare the retired geometry subscriber and registered file action on a built candidate and a captured wheel."""
import os
from pathlib import Path
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

here=Path(__file__).resolve().parent
repo=Path(sp.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
base='1b370439f92713b08165c01ed340e01d72442e42'
domain=Path('/nix/store/3v2w5hdrpzwx3w8svda35lyrq9jwqbc8-zlib-1.3.2/lib/libz.so.1.3.2')
editor, wheel = map(lambda arg: Path(arg).resolve(),sys.argv[1:3])
native=editor/'.lake/build/bin/patchelf'

def historical(name):
    return sp.check_output(['git','-C',repo,'show',f'{base}:editor/proofs/{name}.lean'],text=True)

with TemporaryDirectory(prefix='patchelf-geometry-client-') as p:
    work=Path(p);sp.run(['git','apply',here/'historical.patch'],cwd=work,check=True)
    source=work/'editor/proofs'
    (source/'ForceStage.lean').write_text(historical('ForceStage'))
    stage=historical('PathConstruction').split('/-- A fitting same-tag')[0].replace('namespace FitPath','open FitPath\nnamespace EarlierFit')
    (source/'EarlierFit.lean').write_text(stage+'end EarlierFit\n')
    (source/'GeometryBridge.lean').write_bytes((here/'GeometryBridge.lean').read_bytes())
    (work/'libz.source').write_bytes(domain.read_bytes())
    def run(cmd,**kw): return sp.run(cmd,check=True,**kw)
    args=(wheel/'importer.args').read_text().splitlines()[:-1]
    for which,options in [('mid',args[3:]),('out',args)]:
        dest=work/which
        run([native,*options,'--output',dest,wheel/'importer.src'])
        assert dest.read_bytes()==(wheel/f'importer.{which}').read_bytes()
    run([native,'--force-rpath','--set-rpath','$ORIGIN','--output',work/'libz.edited',work/'libz.source'])
    for name in ['libz.source','libz.edited']:
        res=run([sys.executable,'-c','import ctypes,sys; z=ctypes.CDLL(sys.argv[1]); z.zlibVersion.restype=ctypes.c_char_p; print(z.zlibVersion().decode())',work/name],capture_output=True,text=True)
        assert res.stdout=='1.3.2\n'
    env=os.environ.copy()
    libs=[source,editor/'proofs/.lake/build/lib/lean',editor/'.lake/build/lib/lean',
          editor/'proofs/.lake/packages/batteries/.lake/build/lib/lean']
    env.update(LEAN_PATH=os.pathsep.join(map(str,libs)),CASE_DIR=str(wheel),ZDIR=str(work))
    for n in ['NeededGeometry','ForcedGeometry','ForceStage','EarlierFit','GeometryBridge']:
        run(['lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean'],cwd=source,env=env)
    run(['lean','-DwarningAsError=true',here/'geometry.lean'],cwd=source,env=env)
    run(['leanchecker','--fresh','GeometryBridge'],cwd=source,env=env)
