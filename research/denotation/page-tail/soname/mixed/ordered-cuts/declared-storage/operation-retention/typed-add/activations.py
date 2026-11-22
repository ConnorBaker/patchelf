"""Replay real PHT election examples through the strict public ADD checker."""
import hashlib,json,os,resource,struct,subprocess,sys,tempfile
from pathlib import Path
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
research=next(p for p in here.parents if p.name=='research')
donor=research/'production-cli-parity/foreign-stored-needed/program-tables/loader-roles'
sys.path.insert(0,str(donor));import processes as examples

def go(prefix,lean,old):
 resource.setrlimit(resource.RLIMIT_CORE,(0,0))
 def h(x):return hashlib.sha256(x).hexdigest()
 with tempfile.TemporaryDirectory(prefix='typed-add-elections-') as root:
  p=Path(root);base=p/'canonical';sp=subprocess.run
  sp(['cc','-fPIC','-nostdlib','-ffreestanding','-fno-stack-protector','-shared','-Wl,-e,_start,-rpath,/original-search-path','-o',base,donor/'observe.c',donor/'owner.c'],check=True)
  probe=p/'opened';sp(['cc','-DOPEN_OBJECT','-o',probe,donor/'observe.c','-ldl'],check=True)
  alt=p/'phdr-other';examples.explicit(base,alt,[1],0x67123456)
  no=p/'heap';examples.heap(base,no)
  zero=p/'zero-incongruent';b=bytearray(base.read_bytes());pos,n=examples.ph(b)
  i=next(i for i in range(n) if examples.ROW.unpack_from(b,pos+i*56)[0] in (4,0x6474e550))
  examples.ROW.pack_into(b,pos+i*56,1,4,1,0,0,0,0,4096);zero.write_bytes(b);zero.chmod(0o755)
  main=p/'Public.lean';main.write_text('import Patchelf.Main\n')
  env=dict(os.environ,LEAN_PATH=str(prefix));results=[]
  def call(args,raw=False):
   r=sp(args,env=env,capture_output=True,timeout=30)
   return dict(rc=r.returncode,out=h(r.stdout) if raw else r.stdout.decode(errors='replace').replace(root,'$TMP').strip(),err=r.stderr.decode(errors='replace').replace(root,'$TMP').strip())
  for src in [base,alt,no,zero]:
   rec=dict(case=src.name,sha=h(src.read_bytes()),original={'main':call([src],True),'opened':call([probe,src],True)},election=call([lean,'--run',here/'Activations.lean',src]),mutations={})
   for nm,cli in [('original',[old]),('checked',[lean,'--run',main])]:
    out=p/'out';out.write_bytes(b'sentinel');out.chmod(0o755)
    r=call(cli+['--add-needed','libc.so.6','--output',out,src])
    rec['mutations'][nm]=dict(call=r,output=h(out.read_bytes()))
    if r['rc']:assert out.read_bytes()==b'sentinel'
    else:rec['mutations'][nm].update(main=call([out],True),opened=call([probe,out],True))
   results.append(rec)
  return results
if __name__=='__main__':print(json.dumps(go(*map(lambda arg:Path(arg).resolve(),sys.argv[1:])),indent=2))
