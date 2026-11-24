"""Run ordinary package transformations, comparing published bytes and timing nine interleaved repetitions."""
from pathlib import Path
import subprocess,sys,os,json,time,statistics,hashlib
w=Path(sys.argv[1]).resolve(); programs=[Path(x).resolve() for x in sys.argv[2:]]
selected=programs[0]; print('binaries',*[hashlib.sha256(x.read_bytes()).hexdigest() for x in programs])
nix=Path('/nix/store')
images={'gnu-short':w/'cases/short.so','gnu-grown':w/'cases/grown.so',
        'zlib':nix/'nw9zbfc171gdsali7fcgl6rayfy5ykkx-zlib-1.3.2/lib/libz.so.1.3.2',
        'sqlite':nix/'vyjbj4l5msqs1mwdq0wb8q2lmd9m285n-sqlite-3.53.3/lib/libsqlite3.so.3.53.3'}
if not images['sqlite'].is_file():images['sqlite'],=images['sqlite'].parent.glob('libsqlite3.so.*.*.*')
env=os.environ.copy()
env.pop('PATCHELF_DEBUG',None)
for role,src in images.items():
  if role.startswith('gnu'):
    args=['--print-needed','--replace-needed','libfirst.so',(w/'cases/new').read_text()]
  else:
    args=['--print-rpath','--set-rpath',subprocess.check_output([selected,'--print-rpath',src],text=True).strip()+':/no-provider']
  observation=None; measured=[[] for _ in programs]
  for i in range(10):
    for j in (range(len(programs)) if i%2==0 else reversed(range(len(programs)))):
      out=w/(role+'-'+str(j)+'.so')
      start=time.perf_counter_ns()
      proc=subprocess.run([programs[j],*args,'--output',out,src],env=env,capture_output=True,check=True)
      dur=time.perf_counter_ns()-start
      obs=(proc.stdout,proc.stderr,hashlib.sha256(out.read_bytes()).hexdigest())
      if observation is None: observation=obs
      assert obs==observation
      if i:measured[j].append(dur)
  print(role,src.stat().st_size,observation[2],json.dumps([[min(ns),statistics.median(ns),max(ns)] for ns in measured]))
