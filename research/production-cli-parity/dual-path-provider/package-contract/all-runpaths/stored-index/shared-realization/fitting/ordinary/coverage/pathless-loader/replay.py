#!/usr/bin/env python3
"""Controlled pinned-loader experiment. Uses existing editors; builds only a tiny guest/provider."""
import argparse,pathlib,tempfile,shutil,subprocess,os,json,hashlib
HERE=pathlib.Path(__file__).resolve().parent
SOURCE='564e872167ba513129451a5b2d000fdd001c2db92cb9ddfd213473e2db5cc7e1'
EDITOR='01a64f02278ec3c2155dee63905855a9492d723ed3c46222b0312e82835fc399'
UPSTREAM='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
def sha(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def main():
 p=argparse.ArgumentParser();p.add_argument('--loader',required=True);p.add_argument('--editor',required=True);p.add_argument('--upstream',required=True);p.add_argument('--libc-directory',required=True);p.add_argument('--cc',default='cc');p.add_argument('--gdb',action='store_true');p.add_argument('--output',required=True);a=p.parse_args()
 for path,h in [(a.loader,SOURCE),(a.editor,EDITOR),(a.upstream,UPSTREAM)]:assert sha(path)==h,(path,sha(path))
 env={k:v for k,v in os.environ.items()if k not in ['LD_LIBRARY_PATH','LD_PRELOAD','LD_AUDIT','LD_DEBUG','LD_DEBUG_OUTPUT']}
 result={'source_sha256':SOURCE,'editor_sha256':EDITOR,'upstream_sha256':UPSTREAM,'request':'$ORIGIN/../lib','request_size':len(b'$ORIGIN/../lib'),'commands':[]}
 with tempfile.TemporaryDirectory(prefix='pathless-loader-replay-')as tmp:
  d=pathlib.Path(tmp);(d/'bin').mkdir();(d/'lib').mkdir();shutil.copy2(a.loader,d/'bin/ld-original')
  def run(args):
   r=subprocess.run(list(map(str,args)),capture_output=True,text=True,env=env);v={'argv':list(map(str,args)),'status':r.returncode,'stdout':r.stdout,'stderr':r.stderr};result['commands'].append(v);return v
  for args in [[a.cc,'-shared','-fPIC','-Wl,-soname,libparcel_loader_probe.so',HERE/'lib.c','-o',d/'lib/libparcel_loader_probe.so'],[a.cc,HERE/'guest.c','-L'+str(d/'lib'),'-lparcel_loader_probe','-o',d/'bin/guest']]:assert run(args)['status']==0
  sentinel=d/'bin/ld-candidate';sentinel.write_bytes(b'SENTINEL');sentinel.chmod(0o640);os.utime(sentinel,ns=(10**18,10**18))
  c=run([a.editor,'--force-rpath','--set-rpath','$ORIGIN/../lib','--output',sentinel,a.loader]);result['sentinel']={'bytes':sentinel.read_bytes().hex(),'mode':oct(sentinel.stat().st_mode&0o777),'mtime_ns':sentinel.stat().st_mtime_ns};assert c['status']==1 and sentinel.read_bytes()==b'SENTINEL'
  assert run([a.upstream,'--force-rpath','--set-rpath','$ORIGIN/../lib','--output',d/'bin/ld-upstream',a.loader])['status']==0
  (d/'bin/ld-upstream').chmod(0o755)
  def guest(loader,explicit=False,guest='guest'):
   return run([d/'bin'/loader,'--inhibit-cache']+(['--library-path',str(d/'lib')+':'+a.libc_directory]if explicit else[])+[d/'bin'/guest])
  for loader in ['ld-original','ld-upstream']:
   for explicit in [False,True]:
    r=guest(loader,explicit);assert r['status']==(-11 if loader=='ld-upstream' else 0 if explicit else 127),r
  assert sha(d/'bin/ld-upstream')=='458ea241aca78210ba25d02678a63aed42dc102b24f5482a4f5776cfb1194cd5'
  raw=(d/'bin/ld-upstream').read_bytes();src=(d/'bin/ld-original').read_bytes()
  for name,oldrows,oldpool in [('restore-old-dynamic',True,False),('mirror-new-dynamic',False,False),('header-only-path',True,True)]:
   b=bytearray(raw);b[0x2fe18:0x2fe18+0x1a0]=(src[0x2fe18:0x2fe18+0x1a0]if oldrows else raw[0x40a68:0x40a68+0x1a0])
   if oldpool:b[0x848:0x848+682]=src[0x848:0x848+682]
   f=d/'bin'/name;f.write_bytes(b);f.chmod(0o755)
   for explicit in [False,True]:guest(name,explicit)
  assert run(['python3',HERE/'spare.py',d,a.libc_directory])['status']==0
  result['spare']=json.loads((d/'spare.json').read_text())
  for row in result['spare']['runs']:
   assert row['status']==(0 if row['tag']==24 and row['explicit'] else 127),row
   if row['tag'] in [15,29]:assert ('DT_RPATH' if row['tag']==15 else 'DT_RUNPATH') in row['stderr'],row
  for tool,name in [(a.upstream,'guest-rpath'),(a.editor,'guest-candidate-rpath')]:
   r=run([tool,'--force-rpath','--set-rpath','$ORIGIN/../lib','--output',d/'bin'/name,d/'bin/guest']);assert r['status']==0;(d/'bin'/name).chmod(0o755);assert guest('ld-original',guest=name)['status']==0
  if a.gdb:
   events=d/'events.json';script=d/'trace.gdb';body=d/'bin/ld-ordinary-body';script.write_text('set pagination off\nset confirm off\nset debuginfod enabled off\nset disable-randomization off\npython\nTRACE_OUTPUT='+repr(str(events))+'\nDUMP_CANDIDATE='+repr(str(body))+'\nend\nsource '+str(HERE/'trace.py')+'\nrun\n')
   run(['gdb','-q','-batch','-x',script,'--args',a.editor,'--force-rpath','--set-rpath','$ORIGIN/../lib','--output',d/'traced',a.loader]);result['events']=json.loads(events.read_text());result['ordinary_body_sha256']=sha(body);body.chmod(0o755);guest('ld-ordinary-body',True)
  result['outputs']={f.name:{'sha256':sha(f),'size':f.stat().st_size}for f in(d/'bin').iterdir()};result['source_unchanged']=sha(a.loader)==SOURCE
 pathlib.Path(a.output).write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()
