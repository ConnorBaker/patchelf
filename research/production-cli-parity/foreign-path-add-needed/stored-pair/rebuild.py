"""Build the actual source qualifier from the given product and five immutable research sources."""
import argparse
import os
from pathlib import Path
import subprocess

p = argparse.ArgumentParser()
for k in ['repo','product','lean','out']:
    p.add_argument('--'+k,required=True,type=Path)
a = p.parse_args()
src = Path(__file__).resolve().parent
out = a.out.resolve()
out.mkdir()
env = os.environ | {'LEAN_PATH':os.pathsep.join(map(str, [out,a.product.resolve()/'.lake/build/lib/lean',
                                    a.product.resolve()/'.lake/packages/Cli/.lake/build/lib/lean']))}
sources = {
    'NoteMemoryView':'66a2fc09d94451a3e9448d094515a191438cdf53',
    'Patchelf/Elf/ClassViewFrame':'571966870bee43d0ba2cfa8af22021ec1251a32e',
    'Patchelf/Elf/ClassDynamicReadback':'e30db2e36c359fa88a970e1781597c987012d7fe',
    'MappedElection':'acc4d25f2ead74356cf5f6305e00da01fae50f2d',
    'SonameProjection':'35192c697dde1a8bfe024adc423d1aa30f58b70d',
}
# A namespace split across library roots needs a single merged search directory.
lib = a.product.resolve()/'.lake/build/lib/lean'
for f in lib.rglob('*'):
    target = out/f.relative_to(lib)
    if f.is_dir(): target.mkdir(exist_ok=True)
    else: target.symlink_to(f)
extras = [('StoredPair',None), ('NeededAction','55e8825669b455d15cf4286ab7c65e53896b514d'),
          ('EqualPath','ca8ba67d07fa6b65359a22b639292186d8039059'), ('Retained',None),
          ('PresentReached','74c792311ef392b0811070fa7acc9c0493095ac0')]
for mod,blob in list(sources.items())+extras:
    inp = out/(mod+'.lean')
    target = out/(mod+'.olean')
    assert not inp.exists() and not target.exists()
    body = (subprocess.check_output(['git','-C',a.repo,'cat-file','blob',blob])
                    if blob else (src/(mod+'.lean')).read_bytes())
    if mod == 'NeededAction':
        body = body.replace(b'normalized,s.selected,s.noNull,',b'normalized,s.selected,')
    if mod == 'PresentReached':
        body = body.replace(b'import EqualPath',b'import Retained')
        body = body.replace(b'List.lookup,foreign,currentStage',b'List.lookup,foreign,bypass c name,currentStage')
    inp.write_bytes(body)
    subprocess.run([a.lean,'-DwarningAsError=true','-o',target,inp],cwd=out,env=env,check=True)
