"""Compare the linked and loaded names before and after the same grouped request."""
from pathlib import Path
import hashlib,json,runpy,subprocess,sys,tempfile
stage,repo,generator=map(Path,sys.argv[1:]); p=repo/'research/production-cli-parity/foreign-official-mips-pages/osabi-path/nonmips/replay.py';read=runpy.run_path(str(p))['read']
source=subprocess.check_output(['git','-C',repo,'show','2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386'])
def H(b):return hashlib.sha256(b).hexdigest()
out={}
with tempfile.TemporaryDirectory() as td:
 w=Path(td); (w/'source').write_bytes(source)
 subprocess.run([sys.executable,generator.resolve()],cwd=w,check=True)
 for tag in (14,0x6ffffefb,0x7ffffffd):
  for start in (7,8):
   name=f'{tag}-{start}';src=w/name;raw=src.read_bytes();before=read(raw)
   row=out[name]=dict(input=H(raw),before=before,editors={})
   for key,bin in [('old',stage/'previous'),('new',stage/'candidate'),('upstream',stage/'reference')]:
    dst=w/'out';dst.write_bytes(b'sentinel');dst.chmod(0o640)
    argv=['--set-os-abi','linux','--force-rpath','--set-rpath','.6','--output','out',name]
    r=subprocess.run([bin,*argv],cwd=w,capture_output=True);b=dst.read_bytes()
    answer=row['editors'][key]=dict(status=r.returncode,stdout=r.stdout.decode(),stderr=r.stderr.decode(),sha=H(b),mode=oct(dst.stat().st_mode&0o777))
    if r.returncode:
     assert b==b'sentinel' and answer['mode']=='0o640'
    else:
     answer['after']=read(b);answer['diff']=[i for i,(x,y) in enumerate(zip(raw,b)) if x!=y] if len(raw)==len(b) else None
    assert src.read_bytes()==raw
   assert row['editors']['old']['status']!=0
   new=row['editors']['new']
   if (tag,start)==(14,7): assert new['status']!=0
   else:
    assert new['status']==0 and new['diff']==[7]
    assert [tag,''] in before['mapped'] and [tag,''] in before['section'] and [tag,''] in new['after']['section']
    assert [tag,'\x03' if start==7 else ''] in new['after']['mapped']
print(json.dumps(out,indent=1))
