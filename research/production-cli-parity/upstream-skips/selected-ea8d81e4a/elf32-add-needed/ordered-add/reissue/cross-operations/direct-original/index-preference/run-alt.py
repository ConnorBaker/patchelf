from pathlib import Path
import subprocess as sp,os,hashlib,json,concurrent.futures as cf
D=Path(__file__).parent;S=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin';sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def one(a):
 t,n=a;src=D/n;out=D/(t+'-'+n);out.write_bytes(b'SENTINEL');out.chmod(0o640);before=sha(src);p=sp.run([S/'lean','--run',D/'Run.lean','--replace-needed','libbar.so','libfoo.so','--output',out,src],env=dict(os.environ,LEAN_PATH=str(D/t)),capture_output=True);assert before==sha(src);return t,n,dict(rc=p.returncode,stderr=p.stderr.decode(),stdout=p.stdout.decode(),input=before,output=sha(out),size=out.stat().st_size,mode=oct(out.stat().st_mode&511))
r={}
with cf.ThreadPoolExecutor(max_workers=2)as pool:
 for t,n,x in pool.map(one,[(t,n)for t in ['alt']for n in ['witnessed-plain','witnessed']]):r.setdefault(n,{})[t]=x;print(t,n,x['rc'],x['stderr'],flush=True)
(D/'alternate-results.json').write_text(json.dumps(r,indent=2))
