from pathlib import Path
import os,sys,struct,hashlib,json,subprocess as sp
from concurrent.futures import ThreadPoolExecutor
w=Path(sys.argv[1]);s=w/'inputs';git=lambda *a:sp.check_output(['git',*a]);sdk=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin'
sdk=Path(os.environ.get('SDK_BIN',sdk))
reader=git('show','2124584cf67ac8585961afc10f4865f7efa8d843:research/production-cli-parity/foreign-soname/ordinary/check.py').decode();ns={'struct':struct};exec(reader[reader.index('def read(data):'):reader.index('def needed_client')],ns);read=ns['read']
sha=lambda x:hashlib.sha256(x).hexdigest()
def sources():
 b=bytearray((s/'source').read_bytes());assert b[4:6]==b'\1\1'
 p=struct.unpack_from('<I',b,32)[0];n=struct.unpack_from('<H',b,48)[0];sz=struct.unpack_from('<H',b,46)[0];sh=next(p+i*sz for i in range(n) if struct.unpack_from('<I',b,p+i*sz+4)[0]==6)
 pos,size=struct.unpack_from('<II',b,sh+16);path=next(i for i in range(0,size,8) if struct.unpack_from('<I',b,pos+i)[0]==15)
 bp=b.copy();struct.pack_into('<I',bp,pos+path,21);(s/'pathless').write_bytes(bp)
 tmp=bytearray(b[pos:pos+size]);struct.pack_into('<I',tmp,path,21)
 split=b.copy();struct.pack_into('<I',split,sh+16,len(split));split+=tmp;(s/'split').write_bytes(split)
 bad=bytearray(b);struct.pack_into('<I',bad,sh+24,0);(s/'bad-link').write_bytes(bad)
 orig=bytearray((s/'libfoo').read_bytes());roles,wire,_,_=ns['read'](orig);name=next(v for t,v,_ in wire if t==1);at=next(at for t,_,at in wire if t==12);struct.pack_into('<II',orig,at,14,name);(s/'named').write_bytes(orig)
 (s/'counted').write_bytes(b'libc.so.6\0tail')
sources()
cases=[
('exec-ignored','source',[]),
('print-early','libfoo',['--print-soname','--print-rpath','--print-needed']),
('path-stored','pathless',['--set-rpath','libc.so.6']),
('path-forced','pathless',['--force-rpath','--set-rpath','libc.so.6']),
('mapped-existing-must-refuse','split',['--force-rpath','--set-rpath','libc.so.6']),
('replaced-path','source',['--force-rpath','--set-rpath','$ORIGIN/libs']),
('path-unknown','pathless',['--set-rpath','/new/longer']),
('empty-path','pathless',['--set-rpath','']),
('counted-path','pathless',['--set-rpath','@'+str(s/'counted')]),
('remove-and-set','source',['--set-rpath','xx','--remove-rpath']),
('existing-add','source',['--add-needed','libc.so.6']),
('counted-add','source',['--add-needed','@'+str(s/'counted')]),
('distinct-add','source',['--add-needed','libfoo.so','--add-needed','libc.so.6','--add-needed','libfoo.so']),
('set-add','pathless',['--set-rpath','libc.so.6','--add-needed','libfoo.so']),
('new-add','libfoo',['--add-needed','new.so','--print-needed']),
('new-path','libfoo',['--set-rpath','$ORIGIN','--print-soname']),
('big-endian','ppc64',['--set-rpath','$ORIGIN/lib','--print-soname','--add-needed','new.so']),
('split-opposite','split',['--set-rpath','libc.so.6']),
('real-print','named',['--print-soname','--print-needed','--set-rpath','libc.so.6']),
('standalone-counted','source',['--add-needed','@'+str(s/'counted')]),
('bad-source','bad-link',['--force-rpath','--set-rpath','libc.so.6','--print-rpath']),
]
def one(c):
 label,src,args=c;src=s/src;b=src.read_bytes();out=w/(label+'.out')
 record={'case':label,'args':[a.replace(str(s)+'/','FIXTURE/') for a in args],'source':sha(b)}
 # Pair on the identical destination and file mode.
 for variant in (['native'] if os.environ.get('ORACLE') else ['base','new']):
  out.write_bytes(b'stationary sentinel');out.chmod(0o640);y=w/variant
  argv=[*([] if label=='standalone-counted' else ['--set-soname','libc.so.6']),*args,'--output',str(out),str(src)]
  driver=w/(label+'-'+variant+'.lean')
  if variant=='native':
   p=sp.run([os.environ['ORACLE'],*argv],capture_output=True);rc_line=str(p.returncode);prefix=p.stdout;err=p.stderr
  else:
   op=w/(label+'.stdout');ep=w/(label+'.stderr')
   driver.write_text('import Patchelf.Main\n#eval do\n  let o ← IO.FS.Handle.mk '+json.dumps(str(op))+' .write\n  let e ← IO.FS.Handle.mk '+json.dumps(str(ep))+' .write\n  IO.withStdout (.ofHandle o) <| IO.withStderr (.ofHandle e) <| main '+json.dumps(argv)+'\n')
   cmd=[str(sdk/'lean'),'--load-dynlib='+str(w/'posix.so'),str(driver)]
   p=sp.run(cmd,cwd=y,env={**os.environ,'LEAN_PATH':str(y),'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_NUM_THREADS':'2'},capture_output=True)
   assert p.returncode==0 and p.stdout.strip() in [b'0',b'1'],(label,p.stdout,p.stderr)
   rc_line=p.stdout.strip();prefix=op.read_bytes();err=ep.read_bytes()
  result=out.read_bytes();rc=int(rc_line)
  if rc:assert result==b'stationary sentinel' and out.stat().st_mode & 0o777==0o640,(label,p.stderr)
  roles=ns['read'](result)[0] if not rc else None
  state={'exit':rc,'stdout':prefix.decode(errors='replace'),'stderr':err.decode(errors='replace'),'digest':sha(result),'bytes':len(result),'roles':roles}
  assert not ('unknown declaration' in state['stderr'] or 'unknown module' in state['stderr'] or 'interpreter' in state['stderr'] and 'unknown' in state['stderr']),state
  if variant!='new':record['outcome']=state
  else:assert state==record['outcome'],(label,record['outcome'],state)
 assert b==src.read_bytes();return record
with ThreadPoolExecutor(3) as pool:records=list(pool.map(one,cases))
(w/('native.json' if os.environ.get('ORACLE') else 'results.json')).write_text(json.dumps(records,indent=2)+'\n')
for r in records:print(r['case'],r['outcome']['exit'],r['outcome']['stderr'][:120],r['outcome']['digest'][:12])
for label,pool,index,count in [('counted-add',1072,162,0),('standalone-counted',2008,218,1)]:
 data=(w/(label+'.out')).read_bytes()
 roles,entries,endian,word=read(data)
 assert endian=='<' and word=='I'
 shoff=struct.unpack_from('<I',data,32)[0]
 stride,total=struct.unpack_from('<HH',data,46)
 dynamic,=[shoff+i*stride for i in range(total) if struct.unpack_from('<I',data,shoff+i*stride+4)[0]==6]
 link=struct.unpack_from('<I',data,dynamic+24)[0]
 assert struct.unpack_from('<I',data,shoff+stride*link+16)[0]==pool
 assert next(n for t,n,_ in entries if t==1)==index
 assert data[pool+index:pool+index+10]==b'libc.so.6\0'
 assert data.count(b'libc.so.6\0tail')==count
 assert roles==[[(1,'libc.so.6'),(1,'libfoo.so'),(1,'libc.so.6'),(15,'/nonexistent')]]*2
