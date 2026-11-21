import argparse,gzip,hashlib,json,os,subprocess,tempfile
from pathlib import Path
p=argparse.ArgumentParser()
for n in ['repo','candidate','upstream','qemu','sysroot','observer','lean','output']:p.add_argument('--'+n,type=Path,required=True)
p.add_argument('--prepare',choices=['candidate','upstream'],default='candidate');p.add_argument('--expect-refusal',action='store_true')
a=p.parse_args();env={k:v for k,v in os.environ.items()if k not in ['LD_LIBRARY_PATH','QEMU_SET_ENV','QEMU_LD_PREFIX']}
def member(n):return gzip.decompress(subprocess.check_output(['git','-C',a.repo,'show','471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/'+n+'.gz']))
def run(cmd):
 r=subprocess.run(list(map(str,cmd)),env=env,capture_output=True)
 return {'args':list(map(str,cmd)),'status':r.returncode,'stdout':r.stdout.decode(errors='replace'),'stderr':r.stderr.decode(errors='replace')}
sha=lambda b:hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory(prefix='mips-nonempty-relocations-')as dd:
 w=Path(dd);main=w/'main';main.write_bytes(member('source'));main.chmod(0o755)
 source=w/'source';source.mkdir();raw=w/'raw';raw.write_bytes(member('libfoo'));src=source/'libfoo.so';(source/'libbar.so').write_bytes(member('libbar'))
 prepared=run([getattr(a,a.prepare),'--force-rpath','--set-rpath','/nonexistent','--output',src,raw]);assert prepared['status']==0,prepared
 original=run([a.qemu,'-L',a.sysroot,'-E','LD_LIBRARY_PATH='+str(source),main]);assert original['status']==46,original
 result={'prepare':prepared,'sourceSHA':sha(src.read_bytes()),'sourceGuest':original}
 dest=w/'target';dest.mkdir();out=dest/'libfoo.so';(dest/'libss').mkdir();(dest/'libss/libbar.so').write_bytes(member('libbar'))
 edit=run([a.candidate,'--force-rpath','--set-rpath','$ORIGIN/libss','--output',out,src]);result['edit']=edit
 if edit['status']==0:
  result['outputSHA']=sha(out.read_bytes());result['readings']=run([a.lean,'--run',a.observer,src,out]);result['guest']=run([a.qemu,'-L',a.sysroot,'-E','LD_LIBRARY_PATH='+str(dest),main]);moved=w/'moved';dest.rename(moved);result['relocatedGuest']=run([a.qemu,'-L',a.sysroot,'-E','LD_LIBRARY_PATH='+str(moved),main])
 a.output.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
 if a.expect_refusal:
  assert edit['status']!=0 and not out.exists(),result
  raise SystemExit(0)
 assert edit['status']==0,result
 assert result['readings']['status']==0 and '[1, 1]'in result['readings']['stdout']and result['guest']['status']==46 and result['relocatedGuest']['status']==46,result
