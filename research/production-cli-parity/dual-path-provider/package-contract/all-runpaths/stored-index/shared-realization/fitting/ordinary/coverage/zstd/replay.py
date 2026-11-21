#!/usr/bin/env python3
"""Native trace and original/candidate/target observer comparison; no editor build."""
import argparse,gzip,hashlib,json,os,pathlib,shutil,subprocess,tempfile
HERE=pathlib.Path(__file__).resolve().parent
SOURCE_SHA='e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f'
NATIVE_SHA='24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768'
CPP_SHA='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
def sha(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def run(args,**kw):
 r=subprocess.run(list(map(str,args)),capture_output=True,text=True,**kw)
 return {'argv':list(map(str,args)),'status':r.returncode,'stdout':r.stdout,'stderr':r.stderr}
def main():
 p=argparse.ArgumentParser();p.add_argument('--source',required=True);p.add_argument('--native',required=True);p.add_argument('--upstream',required=True);p.add_argument('--lean',required=True);p.add_argument('--prefix',required=True);p.add_argument('--output',required=True);p.add_argument('--gdb',action='store_true');a=p.parse_args()
 for path,digest in [(a.source,SOURCE_SHA),(a.native,NATIVE_SHA),(a.upstream,CPP_SHA)]:assert sha(path)==digest,(path,sha(path))
 with tempfile.TemporaryDirectory(prefix='zstd-replay-') as tmp:
  d=pathlib.Path(tmp); outputs={};rec={'request_hex':b'$ORIGIN/../lib'.hex(),'request_length':len(b'$ORIGIN/../lib'),'source_sha256':sha(a.source),'commands':[],'loads':[]}
  for name,tool in [('normal',a.native),('upstream',a.upstream)]:
   out=d/(name+'.so');out.write_bytes(b'SENTINEL');out.chmod(0o640);os.utime(out,ns=(10**18,10**18))
   r=run([tool,'--force-rpath','--set-rpath','$ORIGIN/../lib','--output',out,a.source]);r.update(sha256=sha(out),size=out.stat().st_size,mode=oct(out.stat().st_mode&0o777),mtime_ns=out.stat().st_mtime_ns);rec['commands'].append(r);outputs[name]=out
   assert sha(a.source)==SOURCE_SHA
  env={**os.environ,'LEAN_PATH':a.prefix}
  cand=d/'candidate.so';r=run([a.lean,'--run',HERE/'Probe.lean',a.source,cand,outputs['upstream']],env=env);rec['observers']=r;assert r['status']==0,r
  rec['candidate_sha256']=sha(cand);outputs['candidate']=cand
  for name,path in [('source',pathlib.Path(a.source)),*outputs.items()]:
   if name=='normal':continue
   for mode in ['LAZY','NOW']:
    code='import ctypes,os,json; l=ctypes.CDLL('+repr(str(path))+', mode=os.RTLD_'+mode+'); l.ZSTD_versionNumber.restype=ctypes.c_uint; print(json.dumps({"objects":{s:ctypes.c_int.in_dll(l,s).value for s in ["g_debuglevel","g_ZSTD_threading_useless_symbol"]},"version":l.ZSTD_versionNumber()}))'
    q=run(['python3','-c',code]);q.update(file=name,mode=mode);rec['loads'].append(q)
  if a.gdb:
   gdbfile=d/'trace.gdb';events=d/'events.json';gdbfile.write_text('set pagination off\nset confirm off\nset debuginfod enabled off\nset disable-randomization off\npython\nTRACE_OUTPUT='+repr(str(events))+'\nend\nsource '+str(HERE/'trace.py')+'\nrun\n')
   r=run(['gdb','-q','-batch','-x',gdbfile,'--args',a.native,'--force-rpath','--set-rpath','$ORIGIN/../lib','--output',d/'traced.so',a.source]);rec['gdb']=r;rec['events']=json.loads(events.read_text());rec['traced_output_exists']=(d/'traced.so').exists()
  rec['source_unchanged']=sha(a.source)==SOURCE_SHA
  pathlib.Path(a.output).write_text(json.dumps(rec,indent=2)+'\n')
if __name__=='__main__':main()
