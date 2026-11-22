from pathlib import Path
import os,sys,json,subprocess as sp
d=Path(__file__).resolve().parent;rows=json.loads((d/'corpus.json').read_text());w=d/'previous'; ld=Path(rows[14]['path']); host=Path(rows[28]['path']);(w/'libcrypto.so.3').exists() or (w/'libcrypto.so.3').symlink_to(host.parent/'libcrypto.so.3')
commands=[]
for i in [2,28]:
 for n in ['source','old','up']:
  path=Path(rows[i]['path']) if n=='source' else w/f'{i}-{n}'
  args=[path,'--noprofile','--norc','-c','printf "%s\\n" "$BASH_VERSION"'] if i==2 else [sys.executable,'-IS','-c',"""import ctypes as c,sys
x=c.CDLL(sys.argv[1]);x.TLS_method.restype=c.c_void_p;print(bool(x.TLS_method()))
try:print(c.c_int.in_dll(x,"package_observation").value)
except ValueError:print('absent')""",path]
  p=sp.run(args,env={k:v for k,v in os.environ.items() if not k.startswith('LD_')},capture_output=True);commands.append([i,n,p.returncode,p.stdout.decode(),p.stderr.decode()])
(d/'package.json').write_text(json.dumps(commands,indent=2))
