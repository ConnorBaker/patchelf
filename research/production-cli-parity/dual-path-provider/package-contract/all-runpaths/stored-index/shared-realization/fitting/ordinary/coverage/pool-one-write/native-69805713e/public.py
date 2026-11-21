"""Bounded ordinary/counting native discriminator; no build or alternative writer."""
from pathlib import Path
import hashlib,json,os,runpy,stat,struct,subprocess,time,sys
HERE=Path(__file__).resolve().parent
S=Path(sys.argv[3]).resolve();old=Path(sys.argv[1]).resolve();new=Path(sys.argv[2]).resolve()
sha=lambda b:hashlib.sha256(b).hexdigest()
helpers=runpy.run_path(str(HERE.parent/'check.py'));tables=helpers['tables']
TEXT=b'$ORIGIN/../lib';operand=S/'operand';operand.write_bytes(TEXT+b'\0tag')
def observation(p):
 b=p.read_bytes();ph,ps,sh,ss,secs,segs,dyn=tables(b);pool=secs[dyn[6]];raw=b[pool[4]:pool[4]+pool[5]];rows=[]
 for at in range(dyn[4],dyn[4]+dyn[5],16):
  t,v=struct.unpack_from('<QQ',b,at)
  if not t:break
  if t in [1,14,15,29]:rows.append([t,raw[v:].split(b'\0',1)[0].decode(errors='backslashreplace')])
 objects=[]
 for si,sym in enumerate(secs):
  if sym[1]!=2:continue
  names=secs[sym[6]];poolnames=b[names[4]:names[4]+names[5]]
  for i,at in enumerate(range(sym[4],sym[4]+sym[5],sym[9])):
   name,info,other,owner,val,size=struct.unpack_from('<IBBHQQ',b,at)
   if info&15!=1 or size!=1 or not 0<owner<len(secs):continue
   h=secs[owner];pos=h[4]+val-h[3]
   if 0<=pos<len(b):objects.append({'symbol':i,'name':poolnames[name:].split(b'\0',1)[0].decode(errors='backslashreplace'),'owner':owner,'value':val,'file':pos,'byte':b[pos]})
 loads=[x for x in segs if x[0]==1];dynamic,=[x for x in segs if x[0]==2];va=dynamic[3]
 origins=[x[2]//4096*4096+va-x[3]//4096*4096 for x in loads if x[3]//4096<=va//4096<(x[3]+x[5]+4095)//4096]
 return {'names':rows,'objects':objects,'pageOrigins':origins,'pageTags':[struct.unpack_from('<Q',b,o)[0] if 0<=o<=len(b)-8 else None for o in origins]}
results={}
for name in ['watch0','watch7','ordered','shadow','zstd','z','dup-last','dup']:
 src=S/'cases'/name;before=sha(src.read_bytes());row={'sourceSHA':before,'source':observation(src),'runs':{}}
 for mode,arg in [('literal',TEXT.decode()),('counted','@'+str(operand))]:
  row['runs'][mode]={}
  for who,exe in [('selected',old),('oneWrite',new)]:
   out=S/(name+'.'+mode+'.'+who);out.write_bytes(b'sentinel');out.chmod(0o640)
   args=['--force-rpath','--set-rpath',arg,'--output',str(out),str(src)]
   t=time.monotonic();p=subprocess.run([exe,*args],capture_output=True,timeout=40);data=out.read_bytes()
   r={'exit':p.returncode,'seconds':time.monotonic()-t,'stdout':p.stdout.decode(errors='backslashreplace'),'stderr':p.stderr.decode(errors='backslashreplace').replace(str(S),'<stage>'),'sha':sha(data),'sentinel':data==b'sentinel','mode':stat.S_IMODE(out.stat().st_mode),'size':len(data)}
   if p.returncode==0:
    r['observed']=observation(out);r['validate']=subprocess.run([exe,'validate',out],capture_output=True).returncode;r['fullCountedOccurrences']=data.count(operand.read_bytes()+b'\0')
   row['runs'][mode][who]=r
 assert sha(src.read_bytes())==before
 results[name]=row
payload={'source':'69805713e','patchSHA':sha((S/'single.patch').read_bytes()),'candidateSHA':sha(new.read_bytes()),'selectedSHA':sha(old.read_bytes()),'cases':results}
(S/'public.json').write_text(json.dumps(payload,indent=2)+'\n')
for n,r in results.items():
 print(n,{m:{k:(v['exit'],v['sha'][:12],v.get('observed',{}).get('pageTags'))for k,v in rs.items()}for m,rs in r['runs'].items()})
