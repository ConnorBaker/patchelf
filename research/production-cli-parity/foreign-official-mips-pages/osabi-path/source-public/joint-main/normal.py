"""Compare both actual process argv orders to the checked grouped byte projection."""
import hashlib,json,os,subprocess,sys,tempfile
from pathlib import Path
def digest(b):return hashlib.sha256(b).hexdigest()
blob,fixtures,expected,record=map(Path,sys.argv[1:])
image=subprocess.check_output(['zstd','-qdc',blob])
assert digest(image)=='df2b697a96cc45859839ac0a356faf074debc77cfa5bce5f9c7170f3b544892e'
fd=os.memfd_create('patchelf-group-joint');os.write(fd,image);exe='/proc/self/fd/'+str(fd)
results={}
with tempfile.TemporaryDirectory() as t:
 root=Path(t); src=root/'input'; out=root/'output'
 for case in ['split','at7','at8']:
  b=bytearray((fixtures/case).read_bytes());b[7]=9;src.write_bytes(b)
  for code,name in [(0,'SYSV'),(3,'Linux')]:
   for force in [False,True]:
    key=f"{case}-{code}-{str(force).lower()}"; want=expected/key
    for order in ['abi-first','path-first']:
     abi=['--set-os-abi',name];path=['--set-rpath','/nonexistent']
     flags=(['--force-rpath'] if force else [])+['--output',str(out)]+(abi+path if order=='abi-first' else path+abi)+[str(src)]
     if out.exists():out.unlink()
     debug=order=='path-first';env=os.environ.copy();env.pop('PATCHELF_DEBUG',None)
     if debug:env['PATCHELF_DEBUG']='1'
     def run():return subprocess.run([exe,*flags],capture_output=True,env=env,pass_fds=[fd])
     q=run(); result={'code':q.returncode,'sha256':digest(out.read_bytes()) if out.is_file() else None,'stderr':q.stderr.decode().replace(str(root),'$CASE'),'debug':debug,'executable':out.is_file() and os.access(out,os.X_OK)}
     if want.is_file():assert q.returncode==0 and out.read_bytes()==want.read_bytes() and result['executable'],(key,result)
     results[key+'-'+order]=result
     if case=='split' and force and code==3 and debug:
      out.unlink();out.mkdir();err=run();assert err.returncode!=0;results['existing-directory']={'code':err.returncode,'stderr':err.stderr.decode().replace(str(root),'$CASE')};out.rmdir()
record.write_text(json.dumps(results,sort_keys=True,indent=2)+'\n')
