"""Check separately supplied VM-candidate bytes, not a rebuilt native editor."""
import argparse, hashlib, importlib.util, json, os, shutil, struct, subprocess, sys
from pathlib import Path
from replay import client_names

p=argparse.ArgumentParser(description=__doc__)
for n in ['repair','data','kit','readers','out']:p.add_argument('--'+n,type=Path,required=True)
a=p.parse_args();a.out.mkdir(exist_ok=False)
sys.path.insert(0,str(a.readers))
spec=importlib.util.spec_from_file_location('anchor',a.readers/'add-needed-anchor.py')
r=importlib.util.module_from_spec(spec);spec.loader.exec_module(r)
lib=a.kit/'cross-i386/prefix/usr/i686-linux-gnu/lib';q=a.kit/'usr/bin/qemu-i386-static'
providers=a.out/'providers';providers.mkdir()
for n in ['libfoo.so','libbar.so']:shutil.copy2(a.data/n,providers/n)
rows=[]
for fixture in ['add-needed-anchor','add-needed-anchor-stripped']:
 original=(a.data/fixture).read_bytes();anchor=struct.unpack('<I',r.Image(original).mapped(0x08001492,4))[0]
 for op,wanted in [('foo',['libbar.so','libc.so.6']),('bar',['libfoo.so','libc.so.6']),('replace',['libbar.so','libbar.so','libc.so.6'])]:
  source=a.repair/(fixture+'.2-'+op);b=source.read_bytes();i=r.Image(b)
  current=next(x[2] for x in i.programs if x[0]==2)
  names=[[s.decode() for s in client_names(i,v)] for v in [anchor,current]]
  assert names==[wanted,wanted],(source,names,wanted)
  row={'file':source.name,'sha256':hashlib.sha256(b).hexdigest(),'expected':wanted,'clients':names,'runs':[]}
  expected='_DYNAMIC' + ''.join(' '+s for s in wanted)+'\nPT_DYNAMIC'+''.join(' '+s for s in wanted)+'\n'
  for moved in [False,True]:
   active=a.out/('relocated-providers' if moved else 'providers')
   if moved:providers.rename(active)
   try:
    for eager in [False,True]:
     for withdrawn in ['', 'libfoo.so','libbar.so']:
      if withdrawn:(active/withdrawn).rename(active/'withdrawn')
      try:
       env={'LC_ALL':'C','PATH':os.defpath}
       if eager:env['LD_BIND_NOW']='1'
       g=subprocess.run([str(q),str(lib/'ld-linux.so.2'),'--inhibit-cache','--library-path',str(active)+':'+str(lib),str(source)],env=env,capture_output=True,text=True,timeout=10)
      finally:
       if withdrawn:(active/'withdrawn').rename(active/withdrawn)
      required=withdrawn=='libbar.so' or (withdrawn=='libfoo.so' and op=='bar')
      assert (g.returncode==127 and withdrawn in g.stderr) if required else (g.returncode==0 and g.stdout==expected),(source,withdrawn,g)
      row['runs'].append({'moved_providers':moved,'eager':eager,'withdrawn':withdrawn,'status':g.returncode,'stdout':g.stdout,'stderr':g.stderr})
   finally:
    if moved:active.rename(providers)
  assert source.read_bytes()==b
  rows.append(row)
(a.out/'results.json').write_text(json.dumps(rows,indent=2)+'\n')
print('PASS: 6 candidate files, both restart observers and 72 actual guest/withdrawal controls')
