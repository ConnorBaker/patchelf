import hashlib,json,os,subprocess as sp
from pathlib import Path
s=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
native=s/'product/lean/.lake/build/bin/patchelf'
records={}
for case,name,request in [('os43','api-src','$ORIGIN/../lib'),('trailer','api-trailer','$ORIGIN/'),('bad','api-bad','$ORIGIN/../lib'),('gap-short','api-gap','$ORIGIN/'),('gap-long','api-gap','$ORIGIN/../lib')]:
 records[case]={}
 src=s/'inputs'/name;original=sha(src)
 for label,exe in [('old',s/'selected'),('final',native)]:
  dest=s/'inputs'/(label+'-api-'+case+'.out');dest.write_bytes(b'existing destination');dest.chmod(0o640);os.utime(dest,ns=(1700000000000000000,1700000000000000000));before=dest.stat()
  args=['--force-rpath','--set-rpath',request,'--output',str(dest),str(src)]
  p=sp.run([exe,*args],capture_output=True,timeout=90);after=dest.stat()
  v={'rc':p.returncode,'stdout':p.stdout.decode(),'stderr':p.stderr.decode().replace(str(dest),'DEST'),'sha':sha(dest),'bytes':after.st_size,'mode':after.st_mode&0o777,'sourceUnchanged':sha(src)==original}
  assert v['sourceUnchanged']
  if p.returncode:assert dest.read_bytes()==b'existing destination' and (after.st_mode,after.st_mtime_ns,after.st_ino)==(before.st_mode,before.st_mtime_ns,before.st_ino)
  else:
   read=sp.run([exe,'--print-rpath',dest],capture_output=True,check=True);v['print']=read.stdout.decode()
  records[case][label]=v
 assert records[case]['old']==records[case]['final'],(case,records[case])
 assert records[case]['final']['rc']==(1 if case in ['bad','gap-long'] else 0)
(s/'api-commands.json').write_text(json.dumps(records,indent=2)+'\n');print('PASS10 actual normal commands, original identity and earliest errors')
