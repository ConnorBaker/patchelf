"""Compare normal production CLIs on frozen b83 ELF worlds with exact current c7 compiler binaries; never edit inputs."""
import argparse,hashlib,json,os,shutil,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('baseline','candidate','worlds','qemu','sysroot','out'):p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();a.out.mkdir(exist_ok=False)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(a.baseline)=='06db2ba6d9c5b17206b9e7e4585e4a57a1d422330e58d60d17e2dae77f2ed88f'
env={'PATH':os.defpath,'LANG':'C'}
records=[]
def call(argv,cwd):
 r=subprocess.run(argv,cwd=cwd,env=env,capture_output=True,timeout=60)
 return r.returncode,r.stdout,r.stderr

def test(group,src,options,native=True):
 w=a.out/group
 if not w.exists():shutil.copytree(a.worlds/group,w,symlinks=True)
 original=w/src; old=sha(original); result=[]
 for tool in (a.baseline,a.candidate):
  dest=w/('migration-output-'+str(len(records))+'-'+str(len(result)))
  dest.write_bytes(b'migration-sentinel');dest.chmod(0o755)
  rc,stdout,stderr=call([os.fsencode(tool),*options,b'--output',os.fsencode(dest),os.fsencode(original)],w)
  emitted=dest.read_bytes();item=dict(status=rc,stdout=stdout.hex(),stderr=stderr.hex(),target=sha(dest))
  if rc==0:
   item['queries']={flag:tuple(x.hex() if isinstance(x,bytes) else x for x in call([tool,flag,dest],w)) for flag in ('--print-rpath','--print-needed')}
   if native:
    item['guest']=[]
    for k,args in enumerate(([],['-E','LD_LIBRARY_PATH='+str(w/'a')],['-E','LD_LIBRARY_PATH='+str(w/'b')])):
     grc,gout,gerr=call([a.qemu,'-L',a.sysroot,*args,dest],w)
     (w/(dest.name+f'.guest{k}.stderr')).write_bytes(gerr)
     item['guest'].append([grc,gout.hex(),gerr.replace(os.fsencode(dest),b'<ELF-FILE>').hex()])
  else:assert emitted==b'migration-sentinel'
  assert sha(original)==old
  result.append(item)
 assert result[0]==result[1],(group,src,options,result)
 records.append(dict(group=group,input=src,input_sha256=old,argv=[x.hex() for x in options],result=result[0]))
 (a.out/'progress.json').write_text(json.dumps(records,indent=2)+'\n')
for st in (15,29):
 for rt in (15,29):
  for goal in (15,29):
   test('modes',f'source-{st}-{rt}',([b'--force-rpath'] if goal==15 else [])+[b'--set-rpath',b'$ORIGIN/a'])
for src in ('main-rp','main-run','shadow-rp','shadow-run'):
 test('spelling',src,([] if src.endswith('-rp') else [b'--force-rpath'])+[b'--set-rpath',b'$ORIGIN/c'])
for src in ('tag','index','padding'):test('operand',src+'.input',[b'--set-rpath',b'$ORIGIN/a'])
for src,old,new in [('raw',b'xx/aaa',b'xx/\xffbb'),('different-indices',b'libchoice.so',b'other.so'),('index',b'xx/aaa',b'xx/bbb'),('nominal',b'libchoice.so',b'other.so'),('shadow',b'libchoice.so',b'other.so')]:
 test('needed',src+'.src',[b'--replace-needed',old,new])
test('needed','ppc-source',[b'--replace-needed',b'libtest.so',b'test.so'],False)
test('roles','source',[b'--set-rpath',b'$ORIGIN/b'])
test('roles','source',[b'--remove-rpath'])
test('none','original',[b'--remove-rpath'])
test('none','first',[b'--remove-rpath'])
report=dict(baseline=sha(a.baseline),candidate=sha(a.candidate),cases=records,scope='paired exact stdout/stderr/status/target bytes and recorded guest worlds; no whole upstream or ABI claim')
(a.out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(dict(cases=len(records),all_equal=True)))
