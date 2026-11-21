import os,pathlib,subprocess as sp,sys,hashlib,json
d=pathlib.Path(sys.argv[1]).resolve();p=pathlib.Path(sys.argv[2]).resolve();sdk=pathlib.Path(sys.argv[3]).resolve()
sha='b1da182d50ac4535a5de7e14daafa8b85e245e85dc7bd758a94c09e69a4912a8'
archive=pathlib.Path.home()/'.cache/patchelf-research/verified-native'/sha/'patchelf.zst'
(d/'Driver.lean').write_text('import Patchelf.Main\n')
with os.fdopen(os.memfd_create('baseline-083-editor'), 'w+b') as f:
 sp.run(['zstd','-qdc',archive],stdout=f,check=True);f.seek(0)
 assert hashlib.file_digest(f,'sha256').hexdigest()==sha;f.flush()
 fd=f.fileno();exe=f'/proc/self/fd/{fd}'; rows=[]
 for name,args in [('print',['--print-rpath']),('set',['--set-rpath','$ORIGIN/libs']),('force',['--force-rpath','--set-rpath','$ORIGIN/libs']),('empty',['--set-rpath','']),('pg',['--page-size','4096','--set-rpath','$ORIGIN/libs']),('long',['--set-rpath','/package/'+'p'*256]),('print-needed',['--print-needed']),('remove',['--remove-rpath'])]:
  data=[]
  for engine,cmd in [('reference',[exe]),('candidate',[str(sdk/'lean'),'--run',str(d/'Driver.lean')])]:
   out=d/'normal-out';out.write_bytes(b'watch-destination')
   a=([*args,'--output',str(out)]if args[0] not in ('--print-rpath','--print-needed')else args)+[str(d/'source.elf')]
   r=sp.run(cmd+a,env={**os.environ,'LEAN_PATH':str(p)},pass_fds=(fd,),capture_output=True)
   data.append((r.returncode,r.stdout.decode(),r.stderr.decode(),len(out.read_bytes()),hashlib.sha256(out.read_bytes()).hexdigest()))
  assert data[0]==data[1],(name,data)
  rows.append([name,*data[0]])
 (d/'commands.json').write_text(json.dumps(rows,indent=2)+'\n');print(rows)
