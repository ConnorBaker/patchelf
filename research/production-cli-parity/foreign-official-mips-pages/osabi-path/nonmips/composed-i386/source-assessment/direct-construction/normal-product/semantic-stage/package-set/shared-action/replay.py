"""Replay from the 9828 source-bound grouped-command proof tier and the upstream i386 fixture."""
import argparse,gzip,hashlib,json,os,shutil,subprocess,tempfile
from pathlib import Path
from audit import audit,sha
from force import run
from fixtures import extents
p=argparse.ArgumentParser()
for n in ('sdk','tier','input','upstream'):p.add_argument('--'+n,type=Path,required=True)
p.add_argument('--verified',type=Path,help='Reuse a complete already verified selected tier after checking the parent source patch and all selected bindings.')
a=p.parse_args();here=Path(__file__).parent.resolve()
sdk=a.sdk.resolve()/'bin';os.environ['PATH']=str(sdk)+os.pathsep+os.environ['PATH']
parent=here/'parent.json.gz';after=here/'selected.json.gz';expected=json.load(gzip.open(after))
assert sha(a.input)=='abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70'
assert sha(a.upstream)=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
with tempfile.TemporaryDirectory() as tmp:
 root=Path(tmp);w=root/'work';w.mkdir();os.environ['LEAN_PATH']=str(w)
 for name,r in json.load(gzip.open(parent)).items():
  stem=Path(*name.split('.'))
  for ext,h in {'.lean':r['source'],'.olean':r['artifact'],**r['facets']}.items():
   f=(a.tier/stem).with_suffix(ext);g=(w/stem).with_suffix(ext)
   assert sha(f)==h,(name,ext)
   g.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(f,g)
 subprocess.run(['patch','-s','-p1','-i',here/'selected.patch'],cwd=w,check=True)
 (root/'version').write_text('0.19.3\n')
 for name,r in expected.items():assert sha((w/Path(*name.split('.'))).with_suffix('.lean'))==r['source'],name
 if a.verified:
  for name,r in expected.items():
   stem=Path(*name.split('.'))
   for ext,h in {'.olean':r['artifact'],**r['facets']}.items():
    f=(a.verified/stem).with_suffix(ext);g=(w/stem).with_suffix(ext)
    assert sha(f)==h,(name,ext)
    shutil.copyfile(f,g)
 else: print('Fresh affected modules:',run(w,parent,after,str(sdk/'lean')))
 assert audit(w,expected.keys())==expected
 for name in ['Compatibility','RoleCases','Bench']:shutil.copyfile(here/(name+'.lean'),w/(name+'.lean'))
 def cmd(*args,**kw):return subprocess.run(args,cwd=w,check=True,**kw)
 cmd('lean','-DwarningAsError=true','-o','Compatibility.olean','Compatibility.lean')
 for name in ('GroupedConstruction','Compatibility'):cmd('leanchecker',name)
 src=root/'source.elf';shutil.copyfile(a.input,src);extents(src,root)
 for name,flags in [('upstream.elf',[]),('different-mode.elf',['--force-rpath'])]:
  cmd(str(a.upstream.resolve()),'--set-os-abi','Linux',*flags,'--set-rpath','$ORIGIN/libs','--output',str(root/name),str(src))
 # RoleCases obtains the selected output through real Main; prime the ordinary case with that Main too.
 initial='import GroupedConstruction\n#eval _root_.main ["--set-os-abi","Linux","--set-rpath","$ORIGIN/libs","--output","../actual-main.elf","../source.elf"]\n'
 (w/'Initial.lean').write_text(initial);cmd('lean','Initial.lean')
 res=cmd('lean','-DwarningAsError=true','-o','RoleCases.olean','RoleCases.lean',capture_output=True,text=True)
 assert res.stdout==(here/'controls.log').read_text()
 bench=cmd('lean','--run','Bench.lean','10000',capture_output=True,text=True)
 print(bench.stdout,end='');print('Source, complete compiler-bound graph, both kernels, ordered role controls and 24 public writes verified.')
