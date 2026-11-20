from pathlib import Path
import json,sys,re,subprocess as sp,shlex
import argparse
p=argparse.ArgumentParser()
p.add_argument('--donor',type=Path,required=True)
p.add_argument('--out',type=Path,required=True)
a=p.parse_args()
base=a.donor.resolve(); e=a.out.resolve(); ir=base/'.lake/build/ir'; prefix=base/'.lake/build'; original=ir/'Patchelf/Elf/MappedPathSet.c.o.export'

def args(trace):return shlex.split(json.loads(trace.read_text())['log'][0]['message'])[1:]
cc=args(original.with_suffix('.export.trace'))
sources={'Resources':e/'Resources.c','MappedPathSet':e/'bound/Patchelf.Elf.MappedPathSet.c','PathVersionNeeds':e/'bound/Patchelf.Elf.PathVersionNeeds.c'}
for m,src in sources.items():
 sp.run([str(src) if x==str(original).replace('.c.o.export','.c') else str(e/(m+'.o')) if x==str(original) else x for x in cc],check=True)
mods=set()
def visit(name):
 if name in mods:return
 mods.add(name)
 p=base/(name.replace('.','/')+'.lean')
 for n in re.findall(r'^(?:public |meta |private )*import (Patchelf[\w.]*)\b',p.read_text(),re.M):visit(n)
visit('Patchelf.Elf.MappedPathSet');obj={str(ir/(n.replace('.','/')+'.c.o.export'))for n in mods}
c=args(prefix/'bin/patchelf.trace')
for mode in ['old','shared']:
 link=[]
 for x in c:
  if x==str(prefix/'bin/patchelf'):link.extend([str(e/mode),str(e/'Resources.o')])
  elif '.c.o.' in x:
   if x not in obj:continue
   if mode=='shared' and x.endswith('/MappedPathSet.c.o.export'):link.append(str(e/'MappedPathSet.o'))
   elif mode=='shared' and x.endswith('/PathVersionNeeds.c.o.export'):link.append(str(e/'PathVersionNeeds.o'))
   else:link.append(x)
  else:link.append(x)
 sp.run(link,check=True);print(mode,len(obj),flush=True)
(e/'native-modules.json').write_text(json.dumps(sorted(mods),indent=2))
