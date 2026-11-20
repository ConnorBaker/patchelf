from pathlib import Path
import subprocess,json,hashlib,concurrent.futures
import argparse
ap=argparse.ArgumentParser();ap.add_argument('--original',type=Path,required=True);ap.add_argument('--candidate',type=Path,required=True);ap.add_argument('--sources',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);args=ap.parse_args()
o=args.out.resolve();o.mkdir(exist_ok=False);old=args.original;new=args.candidate;sources=args.sources
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run(cmd):
 r=subprocess.run(list(map(str,cmd)),capture_output=True);return {'argv':list(map(str,cmd)),'exit':r.returncode,'stdoutHex':r.stdout.hex(),'stderrHex':r.stderr.hex()}
expected={'p0m0':'1a5eb4ac28acefca455befaee6c12c7c0e6ac0b0e464b5803ec34ad0f6286d61','p0m1':'6b498fa1c4d275cbf158db3c4d70556b29c90184b0f1b6fcea6dce300ecf8756','p1m0':'9ddf300795a2abf0b8c55cfe423de6e7aa141f3397b0b0cf9366347096ae4781','p1m1':'9e090fe33b102e3543023ce005f9e7b97921c9b57bf5be9d6085ed862196dc64'}
requests={'head':b'\0tail\xfe','mid':b'/p\0tail\xff','same':b'/independent/sufficiently/long/lookup/path\0suffix','empty':b'','plain':b'/new'}
for label,raw in requests.items():(o/label).write_bytes(raw)
cases=[(f,req,mode) for f in ['p0m0','p0m1','p1m0','p1m1'] for req in ['head','mid','same'] for mode in [False,True]]+ [('p1m1',req,mode) for req in ['empty','plain'] for mode in [False,True]]
def test(case):
 f,req,force=case;src=sources/(f+'.so');name=f+'-'+req+'-'+str(force);h=sha(src);assert h==expected[f];results={}
 for role,tool in [('original',old),('observed',new)]:
  dst=o/(name+'-'+role+'.so');dst.write_bytes(b'SENTINEL')
  cmd=[tool,*(['--force-rpath'] if force else []),'--set-rpath','@'+str(o/req),'--output',dst,src]
  r=run(cmd);r['outputSha256']=sha(dst);r['size']=dst.stat().st_size;results[role]=r
 a,b=results.values();same=all(a[k]==b[k] for k in ['exit','stdoutHex','stderrHex','outputSha256','size']);assert same,(name,results)
 assert sha(src)==h
 return dict(name=name,sourceSha256=h,operandHex=requests[req].hex(),force=force,results=results,exact=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:r=list(pool.map(test,cases))
(o/'report.json').write_text(json.dumps(r,indent=2)+'\n');print('PASS',len(r),'normal CLI source/output/error/diagnostic exact comparisons; candidate interpreted, original native; no new product build')
