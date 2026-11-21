from pathlib import Path
import subprocess as sp,os,json,hashlib,concurrent.futures as cf
D=Path(__file__).parent;S=Path(os.environ['DIRECT_SDK']);sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();cases=['add-needed-anchor.2','add-needed-anchor-stripped.2','ordinary.2','equal','different','short','blocked','invalid','empty'];out={}
def one(arg):
 tier,n=arg;dst=D/(tier+'-'+n);dst.write_bytes(b'DIRECT SENTINEL');dst.chmod(0o640);before=sha(D/n);e=dict(os.environ,LEAN_PATH=str(D/('lower' if tier=='direct' else 'baseline')),PATH=str(S)+':'+os.environ['PATH']);p=sp.run([S/'lean','--run',D/'Run.lean','--remove-needed','libfoo.so','--output',dst,D/n],env=e,capture_output=True);assert sha(D/n)==before
 return tier,n,dict(rc=p.returncode,stdout=p.stdout.decode(errors='replace'),stderr=p.stderr.decode(errors='replace'),input=before,output=sha(dst),size=dst.stat().st_size,mode=oct(dst.stat().st_mode&0o777),equals_staged=(dst.read_bytes()==(D/(n+'-foo')).read_bytes())if(D/(n+'-foo')).exists()else None)
with cf.ThreadPoolExecutor(max_workers=2)as pool:
 for tier,n,r in pool.map(one,[(t,n)for n in cases for t in ['direct','baseline']]):out.setdefault(n,{})[tier]=r;print(n,tier,r['rc'],r['equals_staged'],flush=True)
(D/'commands.json').write_text(json.dumps(out,indent=2)+'\n')
