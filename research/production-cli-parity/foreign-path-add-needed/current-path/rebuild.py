"""Recompile the existing source qualifiers against one supplied coherent product."""
import argparse,os,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ['repo','product','lean','out']:p.add_argument('--'+k,required=True,type=Path)
a=p.parse_args();src=Path(__file__).resolve().parent
out=a.out.resolve();out.mkdir()
lib=a.product.resolve()/'.lake/build/lib/lean'
for f in lib.rglob('*'):
    dest=out/f.relative_to(lib)
    if f.is_dir():dest.mkdir(exist_ok=True)
    else:dest.symlink_to(f)
env=os.environ|{'LEAN_PATH':os.pathsep.join([str(out),str(a.product.resolve()/'.lake/packages/Cli/.lake/build/lib/lean')])}
orig={'NoteMemoryView':'66a2fc09d94451a3e9448d094515a191438cdf53',
'Patchelf/Elf/ClassViewFrame':'571966870bee43d0ba2cfa8af22021ec1251a32e',
'Patchelf/Elf/ClassDynamicReadback':'e30db2e36c359fa88a970e1781597c987012d7fe',
'MappedElection':'acc4d25f2ead74356cf5f6305e00da01fae50f2d',
'SonameProjection':'35192c697dde1a8bfe024adc423d1aa30f58b70d',
'NeededAction':'55e8825669b455d15cf4286ab7c65e53896b514d'}
for mod in list(orig)+['EqualPath','Reached']:
    if mod in orig:body=subprocess.check_output(['git','-C',a.repo,'cat-file','blob',orig[mod]])
    else:body=(src/(mod+'.lean')).read_bytes()
    if mod=='NeededAction':
        body=body.replace(b'addDynamicNeededBytes,normalized,s.selected,s.noNull,',
                          b'addDynamicNeededBytes,normalized,s.selected,')
    lean=out/(mod+'.lean');olean=out/(mod+'.olean')
    assert not lean.exists() and not olean.exists(),mod
    lean.write_bytes(body)
    subprocess.run([a.lean,'-DwarningAsError=true','-o',olean,lean],cwd=out,env=env,check=True)
