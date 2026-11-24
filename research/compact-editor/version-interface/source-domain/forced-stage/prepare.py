from pathlib import Path
import os,runpy,sys,subprocess,zipfile,shutil
from argparse import ArgumentParser
parser=ArgumentParser(description='Capture the actual auditwheel options, input and emitted native extensions.')
parser.add_argument('packages',type=Path)
parser.add_argument('patchelf',type=Path)
args=parser.parse_args()
packages=args.packages.resolve(); packages.mkdir(parents=True,exist_ok=True)
native=args.patchelf.resolve()
m=runpy.run_path(str(Path(__file__).resolve().parent.parent/'wheels.py'))
for single in [False,True]:
 for resident in [False,True]:
  name=('single' if single else 'default')+('-resident' if resident else '-fresh')
  w=packages/name;w.mkdir()
  wheel,donor=m['make'](w,single,resident)
  tool=w/'tools';tool.mkdir()
  src=w/'original.so'
  shell=tool/'patchelf'
  shell.write_text('#!/bin/sh\nif [ "$1" = "--replace-needed" ]; then\n for file do :; done\n cp "$file" "$INPUT"\n printf "%s\\n" "$@" > "$TRACE"\nfi\nexec "$EDITOR_UNDER_TEST" "$@"\n');shell.chmod(0o755)
  env=dict(os.environ,PATH=str(tool)+':'+os.defpath,EDITOR_UNDER_TEST=str(native),INPUT=str(src),TRACE=str(w/'args'))
  subprocess.run([sys.executable,'-m','auditwheel','repair','--plat','manylinux_2_39_aarch64','-w',w/'wheelhouse',wheel],env=env,check=True,capture_output=True)
  args=(w/'args').read_text().splitlines()[:-1];_,old,new,force,flag,path=args
  assert (force,flag)==('--force-rpath','--set-rpath')
  repaired,=(w/'wheelhouse').glob('*.whl')
  with zipfile.ZipFile(repaired) as z: z.extractall(w/'moved')
  final=w/'moved/relocprobe/engine.so';mid=w/'mid.so';seq=w/'seq.so'
  subprocess.run([native,force,flag,path,'--output',mid,src],check=True)
  subprocess.run([native,'--replace-needed',old,new,'--output',seq,mid],check=True)
  assert seq.read_bytes()==final.read_bytes()
  donor.rename(w/'original-provider-withdrawn')
  assert m['BASE']['load'](w/'moved').stdout=='73\n'
  (w/'new').write_text(new);(w/'path').write_text(path)
  print(name,m['inputs'](src)[:3],m['pool_extent'](src),m['pool_extent'](mid),m['pool_extent'](final))
