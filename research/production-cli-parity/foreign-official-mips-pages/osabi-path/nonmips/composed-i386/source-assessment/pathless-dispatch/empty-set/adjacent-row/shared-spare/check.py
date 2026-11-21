"""Compare complete prior/successor grouped outputs and both source predicates."""
import hashlib,json,os,struct,subprocess
from pathlib import Path
from prepare import put,word
d=Path.cwd()
r=json.loads((d/'results.json').read_text());binary=os.environ['PRIOR']
sdk=Path(os.environ['SDK']).resolve()
def run(cmd, tier):
 env=dict(os.environ,LEAN_PATH=f'{tier}:{os.environ["LOWER"]}')
 return subprocess.run(cmd,capture_output=True,text=True,env=env)
def call(n,f,engine):
 tier=d/('shared/run' if engine=='shared' else 'run')
 out=d/'checked-output';out.write_bytes(b'sentinel');out.chmod(0o755)
 cmd=([binary] if engine=='native' else [str(sdk/'bin/lean'),'--run','MainTrial.lean'])
 a=run(cmd+['--set-os-abi','linux',*(['--force-rpath'] if f else []),'--set-rpath','$ORIGIN/libs','--output',str(out),n],tier)
 return [a.returncode,a.stderr.strip(),hashlib.sha256(out.read_bytes()).hexdigest()]
b=Path('original').read_bytes()
ph,sh=word(b,28),word(b,32);ps,pn,ss,sn=struct.unpack_from('<4H',b,42)
p,=[ph+i*ps for i in range(pn) if word(b,ph+i*ps)==2]
s,=[sh+i*ss for i in range(sn) if word(b,sh+i*ss+4)==6]
o,n=word(b,p+4),word(b,p+16)
for index,delta in [('first-value',-4),('second-value',4)]:
 x=bytearray(b);put(x,o+n+delta,0x11223344);Path(index).write_bytes(x)
 for i in [p+16,p+20,s+20]:put(x,i,n+8)
 Path(index+'-wide').write_bytes(x)
receipt={}
for name in [*r,'first-value','second-value']:
 row={};receipt[name]=row
 for engine in ['previous','shared']:
  tier=d/('shared/run' if engine=='shared' else 'run')
  rd=run([sdk/'bin/lean','--run','Trial.lean',name,'checked-claim'],tier)
  row[engine+'-source']=[rd.returncode,rd.stderr.strip()]
 for force in [True,False]:
  key='trial-'+('forced' if force else 'ordinary')
  prior=r[name][key] if name in r else None
  old=([prior['exit'],prior['err'],prior['sha']] if prior is not None else call(name,force,'previous'))
  new=call(name,force,'shared')
  assert old==new,(name,force,old,new)
  row[key]=new
  if not prior:row['wide-'+str(force)]=call(name+'-wide',force,'native')
print(json.dumps(receipt,sort_keys=True,indent=2))
