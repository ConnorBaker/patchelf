from pathlib import Path
import os,sys,subprocess,json,hashlib,shutil
if len(sys.argv) != 7:
    raise SystemExit('usage: raw.py FIXTURE EXE LEAN LEAN_PATH WITNESS_RUN OUTPUT')
fix, exe, lean = [Path(s).resolve() for s in sys.argv[1:4]]
libs = sys.argv[4]
runner = Path(sys.argv[5]).resolve()
a = Path(sys.argv[6]).resolve()
a.mkdir(parents=True, exist_ok=False)
sha=lambda b:hashlib.sha256(b).hexdigest()
allresults={}
for name,old in [('plain',b'libalpha.so'),('byte',b'libalph\xff.so'),('replacement-codepoint',b'liba\xef\xbf\xbdh.so'),('at-literal',b'lib@lpha.so')]:
 assert len(old)==11
 dst=a/name; dst.mkdir(exist_ok=True); orig=(fix/'split-consumer').read_bytes(); src=orig.replace(b'libalpha.so',old); (dst/'input.elf').write_bytes(src); (dst/'input.elf').chmod(0o755)
 new=old[3:]; (dst/'old').write_bytes(old); (dst/'new').write_bytes(new)
 cand=dst/'actual'; witness=dst/'witness'
 for z in (cand,witness): z.unlink(missing_ok=True)
 env=dict(os.environ,LEAN_PATH=libs,NEEDED_INPUT=str(dst/'input.elf'),NEEDED_OUTPUT=str(witness),NEEDED_OLD=str(dst/'old'),NEEDED_NEW=str(dst/'new'))
 ck=subprocess.run([lean,'-DwarningAsError=true',runner],cwd=runner.parent,capture_output=True,env=env)
 if ck.returncode: raise ValueError(ck.stdout,ck.stderr)
 run=subprocess.run([os.fsencode(exe),b'--replace-needed',old,new,b'--output',b'actual',b'input.elf'],cwd=dst,capture_output=True)
 assert run.returncode==0 and cand.read_bytes()==witness.read_bytes(),(run.stderr,ck.stderr)
 query=subprocess.run([exe,'--print-needed',cand],capture_output=True)
 assert query.returncode==0 and new in query.stdout.splitlines()
 loads={}
 for wrld,pn in [('old',old),('new',new)]:
  p=dst/('providers-'+wrld); p.mkdir(exist_ok=True)
  shutil.copy2(fix/'original/libalpha.so',os.fsdecode(os.fsencode(p)+b'/'+pn));shutil.copy2(fix/'original/libbeta.so',p/'libbeta.so')
  for q in [dst/'input.elf',cand]:
   e=dict(os.environ,LD_LIBRARY_PATH=str(p))
   rt=subprocess.run([q],cwd=dst,env=e,capture_output=True)
   loads[wrld+'-'+q.name]=rt.returncode
 assert loads=={'old-input.elf':0,'old-actual':127,'new-input.elf':127,'new-actual':0},loads
 allresults[name]=dict(index2=old.hex(),index3=new.hex(),source=sha(src),target=sha(cand.read_bytes()),changed_offsets=[i for i,(x,y) in enumerate(zip(src,cand.read_bytes())) if x!=y],print_hex=query.stdout.hex(),loads=loads)
(a/'raw-results.json').write_text(json.dumps(allresults,indent=2)+'\n')
