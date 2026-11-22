from paired import *
import resource
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
src=d/'final-cases';rec=load(next(r.glob('research/**/split-stop/verified.json.gz')))['cases']
env={k:v for k,v in os.environ.items() if not k.startswith('LD_')}
def exec_(args):
 q=sp.run(args,capture_output=True,env=env,timeout=10)
 return [q.returncode,q.stdout.decode(errors='replace'),q.stderr.decode(errors='replace')]
matrix={};commands={'previous':d/'previous','candidate':ed,'upstream':kit.REFERENCE}
for name in sorted(set(rec)|{f'cut{cut}-{mode}'for cut in [32,96,184,192,200,208]for mode in [0,2,6]}):
 f=src/name; h0=suite.digest(f);rows={}
 for tag,editor in commands.items():
  dst=src/(tag+'-'+name);dst.write_bytes(b'sentinel');dst.chmod(0o640);st=dst.stat()
  cmd=exec_([editor,'--add-rpath','x','--output',dst,f]);sha=suite.digest(dst)
  item={'cli':cmd,'sha':sha,'mode':oct(dst.stat().st_mode&0o777)}
  if cmd[0]:
   assert dst.read_bytes()==b'sentinel' and st.st_mtime_ns==dst.stat().st_mtime_ns and dst.stat().st_mode==st.st_mode
   item['preserved']=True
  if name in rec and tag=='candidate':
   exp=rec[name];assert exp['source']==h0 and exp['destination']==sha and [cmd[0],cmd[1].strip(),cmd[2].strip()]==exp['normal'],(name,item,exp)
  rows[tag]=item
 assert suite.digest(f)==h0
 matrix[name]={'source':h0,'certificate':rec.get(name,{}).get('certified'),'inPriorMatrix':name in rec,'outcomes':rows}
put('cuts.json.gz',matrix)
prints={}
for n,exp in load(d/'permissive/controls.json').items():
 f=d/'permissive'/('size-'+n);z={tag:exec_([e,'--print-needed',f]) for tag,e in commands.items()}
 assert z['candidate']==z['previous']==exp['lean'] and z['upstream']==exp['cpp']
 prints[n]={'source':suite.digest(f),'outcomes':z}
put('printed.json.gz',prints)
