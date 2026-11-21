from pathlib import Path
import subprocess as sp,os,json,hashlib,concurrent.futures as cf
D=Path(__file__).parent;S=Path(os.environ['DIRECT_SDK']); sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cases=[('duplicate-source-remove',['--remove-needed','libfoo.so']),('cache-absent',['--remove-needed','not-present.so']),('cache-hit',['--remove-needed','libfoo.so']),('absent',['--remove-needed','not-present.so']),('duplicate-request',['--remove-needed','libfoo.so','--remove-needed','libfoo.so']),('empty-name',['--remove-needed','']),('print',['--print-needed','--print-rpath','--remove-needed','libfoo.so']),('absent-print',['--print-needed','--remove-needed','not-present.so'])]
def one(a):
 tier,n,args=a;src=D/('duplicate-source' if n.startswith('duplicate-source') else 'marked-cache' if n.startswith('cache-') else 'add-needed-anchor.2');dst=D/(tier+'-edge-'+n);dst.write_bytes(b'SENTINEL');dst.chmod(0o640);b=sha(src);e=dict(os.environ,LEAN_PATH=str(D/('lower'if tier=='direct'else'baseline')),PATH=str(S)+':'+os.environ['PATH']);p=sp.run([S/'lean','--run',D/'Run.lean',*args,'--output',dst,src],env=e,capture_output=True);assert sha(src)==b
 return tier,n,dict(args=args,rc=p.returncode,stdout=p.stdout.decode(errors='replace'),stderr=p.stderr.decode(errors='replace'),input=b,output=sha(dst),identity=dst.read_bytes()==src.read_bytes(),size=dst.stat().st_size,mode=oct(dst.stat().st_mode&511))
out={}
with cf.ThreadPoolExecutor(max_workers=2)as pool:
 for t,n,r in pool.map(one,[(t,n,args)for n,args in cases for t in['direct','baseline']]):out.setdefault(n,{})[t]=r;print(n,t,r['rc'],r['identity'],repr(r['stderr']),flush=True)
(D/'edges.json').write_text(json.dumps(out,indent=2)+'\n')
