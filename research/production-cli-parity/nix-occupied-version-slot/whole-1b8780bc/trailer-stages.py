"""Compare original nonempty and empty file suffixes through varied ordinary SET requests."""
from pathlib import Path
from collections import Counter
import hashlib,sys,os,json,subprocess
old,mid,prev,new,cpp,original,payload,output=map(lambda x:Path(x).resolve(),sys.argv[1:]);output.mkdir()
key=payload.read_bytes();whole=original.read_bytes();assert whole.endswith(key) and whole.count(key)==1
def run(xs):
 c=subprocess.run(xs,capture_output=True,timeout=30);return[c.returncode,c.stdout.hex(),c.stderr.hex()]
def digest(b):return hashlib.sha256(b).hexdigest()
editors={'fc6':old,'9459':mid,'d9':prev,'1b':new,'C++':cpp}
d={'original':digest(whole),'footer':digest(key),'length':len(key),'editors':{n:digest(e.read_bytes()) for n,e in editors.items()},'observations':{}}
for kind,src in [('suffix',whole),('empty',whole[:-len(key)])]:
 f=output/(kind+'.elf');f.write_bytes(src);f.chmod(0o755)
 for tag,exe in editors.items():
  for label,request in [('same','/old'),('short','/n'),('long','/lib/'+'0'*200)]:
   for mode,flags in [('plain',[]),('debug',['--debug']),('force',['--force-rpath']),('print',['--print-rpath'])]:
    k='/'.join([kind,tag,label,mode]);dest=output/(k.replace('/','-')+'.elf')
    action=run([exe,*flags,'--set-rpath',request,'--output',dest,f]);row=dict(command=action);assert action[0]==0,(k,action)
    b=dest.read_bytes();r=run([cpp,'--print-rpath',dest]);g=run([dest])
    row.update(sha=digest(b),size=len(b),sameOriginal=b==src,payloadCopies=b.count(key),payloadAt=b.find(key),footerAtEOF=b.endswith(key),rpath=r,requested=r[:2]==[0,(request+'\n').encode().hex()],guest=g,originalSHA=digest(f.read_bytes()))
    d['observations'][k]=row
 assert f.read_bytes()==src
(output/'receipt.json').write_text(json.dumps(d,indent=2)+'\n')
