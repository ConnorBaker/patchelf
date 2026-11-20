import concurrent.futures,json,os,subprocess,sys
from pathlib import Path
d=Path(sys.argv[1]);cmd=sys.argv[2:]
def case(pair):
 delta,query=pair
 src=d/f'program{delta}.so'; out=d/f'joint{delta}-{int(query)}.so';out.write_bytes(b'sentinel')
 r=subprocess.run([*cmd,*(['--print-rpath'] if query else []),'--set-rpath','/x','--output',out,src],capture_output=True)
 info=[delta,r.returncode,r.stdout.decode(),r.stderr.decode(),out.read_bytes()==b'sentinel']
 if delta<0: assert info[1:]==[1,'','patchelf: unterminated DYNAMIC\n' if query else 'patchelf: unterminated dynamic table\n',True],info
 else: assert info[1:]==[0,'/old\n' if query else '','',False],info
 return [query,*info]
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex: print(json.dumps(list(ex.map(case,[(d,q) for d in [-1,0,1,15,16] for q in [False,True]])),indent=2))
