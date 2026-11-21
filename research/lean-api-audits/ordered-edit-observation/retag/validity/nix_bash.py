"""Check the source theorem's eligibility separately from loader path precedence."""
from pathlib import Path
import hashlib,json,os,shutil,struct,subprocess,sys,tempfile
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[3]/'production-cli-parity/dual-path-provider'))
from installed_bash import ORIGINAL,NEW,guest,dynamic,paths

def version_and_scope(exe):
 obs=guest(exe)
 return {field:obs[field] for field in ("version","local_providers")}

src,cpp=map(lambda p:Path(p).resolve(),sys.argv[1:])
def sha(b):return hashlib.sha256(b).hexdigest()
def cmd(*args):return subprocess.check_output(args,text=True).strip()
data=src.read_bytes()
assert sha(data)==ORIGINAL and sha(cpp.read_bytes())=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
[(tag,old)]=paths(data)
assert tag==29
rows,_=dynamic(data)
pos=next(i for i,r in enumerate(rows) if r[1]==0)
assert rows[pos+1][1]==0
idx=next(r[2] for r in rows if r[1]==29)
b=bytearray(data)
struct.pack_into('<qQ',b,rows[pos][0],29,idx)
with tempfile.TemporaryDirectory() as t:
 w=Path(t); pkg=w/'pkg'
 (pkg/'bin').mkdir(parents=True)
 (pkg/'lib').mkdir()
 for name in ('libc.so.6','libdl.so.2'):shutil.copyfile(Path(old)/name,pkg/'lib'/name)
 dup=w/'duplicate';dup.write_bytes(b)
 fitted=w/'after-set'
 cmd(cpp,'--set-rpath',NEW,'--output',fitted,dup)
 result={'original':ORIGINAL,'original_count':len(paths(data)),'cases':{}}
 for label,image,text in [('duplicate',dup,old),('after-set',fitted,NEW)]:
  exe=pkg/'bin/bash'
  shutil.copyfile(image,exe)
  exe.chmod(0o755)
  prior=version_and_scope(exe)
  probe=cmd('lean','-DwarningAsError=true','--run',here/'Controls.lean',image,text)
  obs=cmd('lean','-DwarningAsError=true','--run',here.parent/'Cases.lean',image,exe,text)
  oracle=w/(label+'.cpp')
  cmd(cpp,'--force-rpath','--set-rpath',text,'--output',oracle,image)
  assert exe.read_bytes()==oracle.read_bytes()
  exe.chmod(0o755)
  after=version_and_scope(exe)
  result['cases'][label]={'source':sha(image.read_bytes()),'output':sha(exe.read_bytes()),'source_paths':paths(image.read_bytes()),'output_paths':paths(exe.read_bytes()),'source_validator':probe,'ordinary':obs,'before_guest':prior,'after_guest':after}
 assert src.read_bytes()==data
 assert all(result['cases']['after-set']['before_guest']['local_providers'].values())
 assert not any(result['cases']['after-set']['after_guest']['local_providers'].values())
 print(json.dumps(result,indent=2))
