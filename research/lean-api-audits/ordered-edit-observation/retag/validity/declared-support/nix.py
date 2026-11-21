"""Run the new original support condition and the historical actual command/projection on two pinned Bash sources."""
from pathlib import Path
import sys,os,hashlib,json,subprocess,struct
sys.dont_write_bytecode=True
repo,w,src,cpp=map(Path,sys.argv[1:]);v=repo/'research/lean-api-audits/ordered-edit-observation/retag/validity';sys.path.insert(0,str(repo/'research/production-cli-parity/dual-path-provider'));from installed_bash import ORIGINAL,NEW,dynamic,paths
def sha(b):return hashlib.sha256(b).hexdigest()
old=json.load(open(v/'nix-bash.json'));b=bytearray(src.read_bytes());assert sha(b)==ORIGINAL and sha(cpp.read_bytes())=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
_,text=paths(b)[0];rs,_=dynamic(b);first=next(p for p,t,k in rs if t==0);idx=next(k for p,t,k in rs if t==29);struct.pack_into('<qQ',b,first,29,idx)
(w/'duplicate').write_bytes(b);subprocess.run([cpp,'--set-rpath',NEW,'--output',w/'after-set',w/'duplicate'],check=True)
res={}
for name,raw in [('duplicate',text),('after-set',NEW)]:
 def lean(p,*args):return subprocess.check_output(['lean','-DwarningAsError=true','--run',p,*args],cwd=w,text=True).strip()
 image=w/name;assert sha(image.read_bytes())==old['cases'][name]['source']
 support=lean(Path(__file__).resolve().parent/'DeclaredCases.lean',name);assert 'declared=true wire=Except.ok ()' in support
 obs=lean(v/'Controls.lean',name,raw);assert obs==old['cases'][name]['source_validator']
 actual=lean(v.parent/'Cases.lean',name,name+'.out',raw);assert actual==old['cases'][name]['ordinary']
 h=sha((w/(name+'.out')).read_bytes());assert h==old['cases'][name]['output']
 res[name]=dict(source=sha(image.read_bytes()),candidate=actual,original=support,transport=obs,output=h)
print(json.dumps(res,indent=2))
