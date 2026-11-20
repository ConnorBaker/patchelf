import concurrent.futures,hashlib,json,os,re,subprocess,sys,time
from pathlib import Path
here=Path(__file__).resolve().parent
check,out,cli,lib,obj,object_read=map(lambda a:Path(a).resolve(),sys.argv[1:])
out.mkdir(exist_ok=False)
def digest(b): return hashlib.sha256(b).hexdigest()
keys=dict(cli='llaxmad0fxwg9a2izaw7bid76lnrnqcl',lib='sdfjjsa4m5m5pddbg7qqd7zymszfpnm3',obj='wqgd8pbgnxrvjqhrywaqfvm0n4l08kp7')
paths=dict(cli=cli,lib=lib,obj=obj)
cases=[(i,m,'absent',keys[i]) for i in ['cli','lib'] for m in ['ordinary','withheld','unwatched-placement']]+[
 ('obj',m,exp,keys['obj']) for m,exp in [('ordinary','present'),('withheld','present'),('ordinary','absent'),('withheld','absent')]]+[('obj','ordinary','present','w7qd8pbgnxrvjqhrywaqfvm0n4l08kp7')]
def run(case):
 tag,mode,expected,key=case
 caseid='-'.join([tag,mode,expected,key[:5]])
 src=paths[tag]; old=src.read_bytes(); dst=out/caseid; sentinel=b'original destination\n'; dst.write_bytes(sentinel)
 stat=dst.stat()
 req='$ORIGIN/new' if tag=='obj' else '/nix/store/nhrkwapk0zzzmc8x1f2k24qpyz9gy5qb-gcc-16.2.0-lib/lib'
 args=[check,'--run',here/'WatchMain.lean',mode,src,dst,req,key,expected]+(['556','32'] if tag=='obj' else [])
 clock=time.monotonic(); result=subprocess.run(args,text=True,capture_output=True)
 bs=dst.read_bytes(); now=dst.stat()
 data=dict(tag=tag,mode=mode,expected=expected,requested=req,key=key,source=str(src),sourceSha=digest(old),sourceKeyCount=old.count(key.encode()),exit=result.returncode,stderr=result.stderr.strip(),stdout=result.stdout.strip(),outSha=digest(bs),unchanged=bs==sentinel,statUnchanged=[now.st_ino,now.st_mtime_ns,now.st_ctime_ns]==[stat.st_ino,stat.st_mtime_ns,stat.st_ctime_ns],sourceUnchanged=digest(src.read_bytes())==digest(old),seconds=round(time.monotonic()-clock,1))
 if result.returncode==0:
  data['outKeyCount']=bs.count(key.encode())
  r=subprocess.run(['readelf','-dW',dst],capture_output=True,text=True,check=True)
  data['readelfPath']=[l.split('[',1)[1].rsplit(']',1)[0] for l in r.stdout.splitlines() if '(RUNPATH)' in l]
  if tag=='obj':
   data['nativeObject']=subprocess.check_output([object_read,dst,'32'],text=True).strip()
 (out/(caseid+'.json')).write_text(json.dumps(data,indent=2))
 print(caseid,result.returncode,data.get('outKeyCount'),result.stderr.strip(),flush=True)
 return data
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as work:
 reports=list(work.map(run,cases))
(out/'receipt.json').write_text(json.dumps(reports,indent=2)+'\n')
for r in reports:
 assert r['sourceUnchanged'],r
 if r['exit']:
  assert r['unchanged'] and r['statUnchanged'],r
 else:
  assert r['readelfPath']==[r['requested']],r
  if r['mode']!='unwatched-placement': assert bool(r['outKeyCount']) == (r['expected']=='present'),r
  if r['tag']=='obj': assert bytes.fromhex(r['nativeObject'])==keys['obj'].encode(),r
 assert (r['exit']!=0)==(r['tag']=='obj' and (r['expected']=='absent' or r['key']!=keys['obj'])),r
