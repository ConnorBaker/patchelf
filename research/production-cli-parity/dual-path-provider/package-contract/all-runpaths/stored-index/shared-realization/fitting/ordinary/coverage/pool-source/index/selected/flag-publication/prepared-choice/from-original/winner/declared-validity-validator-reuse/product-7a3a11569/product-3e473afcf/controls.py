from pathlib import Path
import hashlib as H,subprocess as sp,os,json,sys,shutil,struct,time
t=Path(__file__).resolve().parent;c=t/'inputs';b=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin'
elf=Path.home()/'.mamba/envs/handheld/lib/libzstd.so.1.5.7'
def sha(p): return H.sha256(p.read_bytes()).hexdigest()
assert sha(elf)=='e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f'
if not (c/'blocked.so').exists():
 data=bytearray((c/'choice-40.so').read_bytes()); start=struct.unpack_from('<Q',data,32)[0]; stride,n=struct.unpack_from('<HH',data,54)
 row,=[r for r in range(start,start+stride*n,stride) if struct.unpack_from('<I',data,r)[0]==0x60000001]
 struct.pack_into('<QQ',data,row+32,57,57);(c/'blocked.so').write_bytes(data)
engine,case=sys.argv[1:3]
native=Path(sys.argv[3]).resolve()
cases={'full':'choice-43.so','plain':'plain.so','40':'choice-40.so','43':'choice-43.so','96':'choice-96.so','both':'blocked.so','original':str(elf),'adaptive':'moved4096.so','tight':'tight-original','keep':'choice-40.so','default':'choice-40.so','io':'choice-40.so','chmod':'choice-40.so'}
original=c/cases[case];before=sha(original); out=c/(engine+'-'+case+'.out')
if case=='full':out.write_bytes(b'existing destination');out.chmod(0o640)
elif case=='io':out.mkdir(exist_ok=True)
elif case=='chmod':out.unlink(missing_ok=True)
else:out.write_bytes(b'existing destination');out.chmod(0o640)
cmd=[str(native)]
env=os.environ|{'LEAN_PATH':str(t/('final' if engine=='final' else 'trial')),'LC_ALL':'C'}
if case=='chmod':
 d=t/('badchmod-'+engine);d.mkdir(exist_ok=True);f=d/'chmod';f.write_text('#!/bin/sh\necho attempt >> "'+str(c/(engine+'-chmod.attempts'))+'"\necho denied-test-chmod >&2\nexit 19\n');f.chmod(0o755);env['PATH']=str(d)+':'+env['PATH']
trace=t/(engine+'-'+case+'.strace')
if case=='full':
 cmd=[sys.executable,'-c','import sys,os,resource,signal; resource.setrlimit(resource.RLIMIT_FSIZE,(8192,8192)); signal.signal(signal.SIGXFSZ,signal.SIG_IGN); os.execv(sys.argv[1],sys.argv[1:])',*cmd]
if case in ['io','chmod','full']:cmd=['strace','-f','-qy','-e','trace=openat,execve,write','-o',str(trace),*cmd]
args=([ '--force-rpath'] if case!='default' else []) + (['--no-clobber-old-sections'] if case=='keep' else []) + ['--set-rpath','$ORIGIN/../lib','--output',str(out),str(original)]
def snapshot(path):
 if not path.is_file(): return None
 st=path.stat();return dict(sha=sha(path),size=st.st_size,mode=st.st_mode&0o777,mtimeNs=st.st_mtime_ns,inode=st.st_ino)
beforeOutput=snapshot(out)
start=time.monotonic();r=sp.run(cmd+args,env=env,capture_output=True,timeout=360)
assert sha(original)==before
ev={'engine':engine,'case':case,'original':before,'argv':args[:-2]+['DEST','SRC'],'rc':r.returncode,'stdout':r.stdout.decode(),'err':r.stderr.decode(),'out':sha(out) if out.is_file() else ('directory' if out.is_dir() else 'absent'),'size':out.stat().st_size if out.exists() else 0,'mode':oct(out.stat().st_mode&0o777) if out.exists() else None,'seconds':round(time.monotonic()-start,2)}
ev['beforeOutput']=beforeOutput;ev['afterOutput']=snapshot(out)
if r.returncode and beforeOutput and ev['out']==beforeOutput['sha']: assert ev['afterOutput']==beforeOutput
if trace.exists():ev['writes']=[i.split('openat',1)[1].split(', O_',1)[-1] for i in trace.read_text().splitlines() if 'openat(' in i and str(out) in i and 'O_WRONLY' in i]
if case=='full':ev['deviceErrors']=[i.split(' = -1 ')[1].split(' ')[0] for i in trace.read_text().splitlines() if 'write(' in i and str(out) in i and ' = -1 ' in i]
if case=='chmod':ev['chmodAttempts']=(c/(engine+'-chmod.attempts')).read_text().splitlines() if (c/(engine+'-chmod.attempts')).exists() else []
(t/(engine+'-'+case+'.json')).write_text(json.dumps(ev,indent=2)+'\n')
print(engine,case,r.returncode,ev['out'][:16],str(ev.get('writes',''))[:120],flush=True)
