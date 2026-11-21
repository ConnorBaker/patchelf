"""Original Bash sources and raw-NULL/positive-payload ablations for the exact 027b classifier."""
import hashlib,json,os,struct,subprocess as sp,sys
from pathlib import Path
sdk,editor,helpers,source,work=map(Path,sys.argv[1:]);env=dict(os.environ)
sys.dont_write_bytecode=True
sys.path.insert(0,str(helpers))
from installed_bash import paths, dynamic, NEW, ORIGINAL
def run(xs,**kw):return sp.run(xs,cwd=work,env=env,check=True,capture_output=True,text=True,**kw)
sha=lambda b:hashlib.sha256(b).hexdigest()
bash=Path('/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash')
orig=bash.read_bytes();assert sha(orig)==ORIGINAL
[[tag,prior]]=paths(orig);assert tag==29
def npath(n):
 b=bytearray(orig); rs=dynamic(b)[0];null=next(r[0] for r in rs if not r[1]);pos,_,idx=next(r for r in rs if r[1]==29)
 if not n:struct.pack_into('<Q',b,pos,15)
 for i in range(n-1):struct.pack_into('<QQ',b,null+16*i,29,idx)
 return b
for i in range(5):(work/('count'+str(i))).write_bytes(npath(i))
run([editor,'--set-rpath',NEW,'--output','input-local','count2'])
loc=(work/'input-local').read_bytes();pos=next(r[0] for r in dynamic(loc)[0] if r[1]==29)
def alias(kind):
 b=bytearray(loc);base=struct.unpack_from('<Q',b,40)[0];n,si=struct.unpack_from('<HH',b,60)
 st=struct.unpack_from('<Q',b,base+si*64+24)[0]
 for j in range(n):
  h=base+j*64;z=st+struct.unpack_from('<I',b,h)[0]
  if b[z:b.index(0,z)]==b'.comment':
   assert struct.unpack_from('<I',b,h+4)[0]==1
   struct.pack_into('<I',b,h+4,kind);struct.pack_into('<QQ',b,h+24,pos,1);return bytes(b)
 raise ValueError('missing .comment')
(work/'alias-progbits').write_bytes(alias(1));(work/'alias-null').write_bytes(alias(0))
rec={}
for name,request in [(f'count{i}',prior) for i in range(5)]+[(n,NEW) for n in ('input-local','alias-progbits','alias-null')]:
 orig=(work/name).read_bytes()
 out=work/(name+'.old');qual=work/(name+'.wire');qual.write_bytes(b'unchanged')
 run([sdk/'lean','--run',source/'Apply.lean',name,request,out])
 p=sp.run([sdk/'lean','--run',source/'Run.lean',name,request,qual],env=env,cwd=work,capture_output=True,text=True)
 actual=out.read_bytes()
 checked=run([sdk/'lean','--run',source/'Check.lean',name,out.name]).stdout.strip().splitlines()
 expected=(not name.startswith('alias'))
 assert (not p.returncode)==expected and (qual.read_bytes()==actual if expected else qual.read_bytes()==b'unchanged')
 assert all(('Except.ok' in row) == (name!='alias-progbits') for row in checked)
 if name.startswith('count'): assert sum(x!=y for x,y in zip(orig,actual))==int(name[-1])
 if name.startswith('alias'):assert (orig[pos],actual[pos])==(29,15)
 rec[name]=dict(source=sha(orig),package=sha(actual),changed=sum(x!=y for x,y in zip(orig,actual)),checked=checked,certificate=p.returncode,diagnostic=p.stderr.strip())
print(json.dumps(rec,indent=2))
