"""Exercise the same application payload in a nominal file hole after upstream places new records."""
import hashlib,json,subprocess,sys,struct
from pathlib import Path
fc,mid,d9,new,cpp,src,key,out=map(lambda x:Path(x).resolve(),sys.argv[1:]);out.mkdir()
key=key.read_bytes();original=src.read_bytes();assert original.count(key)==1 and not original.endswith(key)
def run(args):
 q=subprocess.run(args,capture_output=True);return [q.returncode,q.stdout.hex(),q.stderr.hex()]
def read(p):
 b=p.read_bytes();return {'size':len(b),'copies':b.count(key),'offset':b.find(key),'footerAtEOF':b.endswith(key),'sha':hashlib.sha256(b).hexdigest(),'marker':b.count(b'application-footer\x00\xff'),'path':run([cpp,'--print-rpath',p]),'guest':run([p])}
old=bytes.fromhex(run([cpp,'--print-rpath',src])[1]).decode().rstrip('\n')
r={'original':read(src),'request0':old,'rows':{}}
for name,exe in [('fc6',fc),('9459',mid),('d9',d9),('1b',new),('upstream',cpp)]:
 for mode,op in [('plain',[]),('force',['--force-rpath']),('debug',['--debug']),('printed',['--print-rpath'])]:
  for length,text in [('same',old),('short','/n'),('long','/new/'+('A'*420))]:
   k=name+'-'+mode+'-'+length;dest=out/k;cmd=run([exe,*op,'--set-rpath',text,'--output',dest,src]);r['rows'][k]={'cmd':cmd,'out':read(dest) if cmd[0]==0 else None}
assert src.read_bytes()==original
(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
print([(k,v['out']['copies'] if v['out'] else 'refuse') for k,v in r['rows'].items() if k.startswith('1b')])
