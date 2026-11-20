from pathlib import Path
import argparse,gzip
import hashlib,json,os,resource,shutil,stat,struct,subprocess

parser=argparse.ArgumentParser()
for arg in ('work','inputs','final','baseline','reference','packet'):parser.add_argument('--'+arg,required=True,type=Path)
a=parser.parse_args();D=a.work.resolve();D.mkdir(parents=True,exist_ok=True);V=a.inputs.resolve();B=a.baseline.resolve();C=a.reference.resolve();F=a.final.resolve();receipt=json.loads((a.packet/'bindings.json').read_bytes());ref=json.load(gzip.open(a.packet/'vm-observations.json.gz'));H=lambda b:hashlib.sha256(b).hexdigest();resource.setrlimit(resource.RLIMIT_CORE,(0,0))
def call(args,env=None):
 r=subprocess.run(args,capture_output=True,env=env,cwd=D);return dict(rc=r.returncode,stdout=r.stdout.decode(errors='replace'),stderr=r.stderr.decode(errors='replace'))
def fields(p):
 b=p.read_bytes();off=struct.unpack_from('<Q',b,32)[0];size,count=struct.unpack_from('<HH',b,54);ph=[struct.unpack_from('<IIQQQQQQ',b,off+j*size)for j in range(count)];pays=[dict(row=x,sha=H(b[x[2]:x[2]+x[5]]))for x in ph if x[0] in (4,0x6474e553,0x600000fb)]
 return dict(sha=H(b),len=len(b),phoff=off,phnum=count,headers=pays)
sent=b'protected pre-existing output\n';rows=[];source={};diff=[]
for row in ref:
 name=row['source'];src=V/name;srcSha=H(src.read_bytes());srcCopy=D/name
 if not srcCopy.exists():shutil.copy2(src,srcCopy)
 assert H(srcCopy.read_bytes())==srcSha;args=[str(2680 if name=='source-4' else 3612),'application-owned-bytes-read-by-the-running-ELF']
 if name not in source:
  sp=D/(name+'.source-strip');strip=call(['strip','--strip-debug','-o',sp,srcCopy]);sp.chmod(0o755)
  source[name]=dict(source=fields(srcCopy),guest=call([srcCopy,*args]),strip=strip,strippedFields=fields(sp),strippedGuest=call([sp,*args]))
 for label,exe in [('successor',F),('6e',B),('upstream',C)]:
  mode=row['mode'];out=D/f'{name}-{mode}-{len(row["request"])}-{label}';out.write_bytes(sent);out.chmod(0o640)
  flags=['--print-rpath'] if mode=='compound' else ['--debug'] if mode=='debug' else ['--force-rpath'] if mode=='forced' else []
  argv=[*flags,'--set-rpath',row['request'],'--output',out,srcCopy];env=dict(os.environ)
  if mode=='env':env['PATCHELF_DEBUG']='1'
  res=call([exe,*argv],env);item=dict(source=name,inputSHA256=srcSha,editor=label,mode=mode,request=row['request'],command=list(map(str,argv)),editorResult=res,sourceUnchanged=H(srcCopy.read_bytes())==srcSha,sentinelRetained=out.read_bytes()==sent,modeAfter=stat.S_IMODE(out.stat().st_mode))
  if res['rc']==0:
   item['final']=fields(out);item['printed']=call([exe,'--print-rpath',out]);out.chmod(0o755);item['guest']=call([out,*args]);s=out.with_suffix('.stripped')
   item['strip']=call(['strip','--strip-debug','-o',s,out]);s.chmod(0o755);item['strippedGuest']=call([s,*args]);item['stripped']=fields(s);s.unlink()
  if label=='successor':
   issues=[]
   if res['rc']!=row['exit']:issues.append('exit')
   if res['rc']!=0 and (not item['sentinelRetained']or item['modeAfter']!=0o640):issues.append('destination')
   if not item['sourceUnchanged']:issues.append('source changed')
   if row['exit']==0 and res['rc']==0:
    if item['final']['sha']!=row['sha']:issues.append('VM output byte mismatch')
    if item['guest']['rc']!=row['guest']['exit'] or item['strippedGuest']['rc']!=row['strippedGuest']['exit']:issues.append('guest')
    if item['printed']['rc']!=0 or item['printed']['stdout']!=row['request']+'\n':issues.append('public path')
    opaque=lambda f:[v for v in f['headers'] if v['row'][0]==0x600000fb]
    if opaque(item['final'])!=opaque(source[name]['source']):issues.append('opaque source')
    if opaque(item['stripped'])!=opaque(source[name]['strippedFields']):issues.append('opaque stripped source')
   if issues:diff.append([name,mode,row['request'],issues])
  rows.append(item);out.unlink()
p=dict(source=receipt['source'],candidate=receipt['native'],base=H(B.read_bytes()),reference=H(C.read_bytes()),vmReceipt=hashlib.sha256((a.packet/'vm-observations.json.gz').read_bytes()).hexdigest(),sourceRows=source,rows=rows,VMComparisonDifferences=diff,stripVersion=call(['strip','--version']))
(D/'controls.json').write_text(json.dumps(p,indent=2)+'\n');print('source files',len(source),'native commands',len(rows),'disagreements',diff)
