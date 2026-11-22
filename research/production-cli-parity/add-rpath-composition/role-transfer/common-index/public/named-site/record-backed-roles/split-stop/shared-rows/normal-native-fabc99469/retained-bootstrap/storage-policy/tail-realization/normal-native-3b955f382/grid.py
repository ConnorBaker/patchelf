from paired import *
import resource,runpy
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
p=next(r.glob('research/**/tail-realization/check152.s')).parent
gnu=runpy.run_path(str(p.parents[1]/'root-review/freestanding.py'));oracle=load(p/'cases.json')
w=d/'grid';w.mkdir();data={};env={'PATH':os.defpath,'LC_ALL':'C'}
def run(argv):return sp.run(argv,cwd=w,env=env,capture_output=True,timeout=15)
def status(f):return run([f]).returncode
def record(f,extra=''):
 b=f.read_bytes();roots=gnu['table_and_pool'](b);name=f.name
 z={'source':h(b),'sourceExit':status(f),'readers':roots,'sourceWords':b[152:155].hex(),'outputs':{}}
 for label,editor in [('fabc',d/'previous'),('upstream',kit.REFERENCE),('candidate',ed)]:
  dest=w/(name+'-'+label);dest.write_bytes(b'sentinel');dest.chmod(0o750);t=dest.stat()
  q=run([editor,'--add-rpath','$ORIGIN/lib','--output',dest,f]);body=dest.read_bytes()
  v={'rc':q.returncode,'stderr':q.stderr.decode(),'stdout':q.stdout.decode(),'sha':h(body)}
  if q.returncode:v['preserved']=body==b'sentinel' and t.st_mode==dest.stat().st_mode and t.st_mtime_ns==dest.stat().st_mtime_ns;assert v['preserved']
  else:v.update(exit=status(dest),path=gnu['read_path'](dest),word152to154=body[152:155].hex(),size=len(body),oldRoots=[gnu['backed'](b,*a)==gnu['backed'](body,*a) for a in roots])
  if label=='candidate' and name in oracle:
   x=oracle[name];assert x['source']==z['source'] and x['rc']==q.returncode,(name,v,x)
   if q.returncode==0:assert (x['out'],x['exit'])==(v['sha'],v['exit'])
  z['outputs'][label]=v;assert b==f.read_bytes()
 data[name]=z
for n in ('exit','check152','check154','bss'):
 txt=(p/('check152.s' if n=='check154' else n+'.s')).read_text()
 if n=='check154':txt=txt.replace('#152','#154')
 (w/(n+'.s')).write_text(txt);assert run(['as',n+'.s','-o',n+'.o']).returncode==0
def make(name,obj,page=4096,prior=False,relro='norelro'):
 f=w/name;assert run(['ld','-shared','--build-id=none','-z',f'max-page-size={page}','-z',relro,'-e','_start',*(['-rpath','/old'] if prior else []),'-o',f,obj+'.o']).returncode==0
 record(f)
for page in (4096,65536):
 for old in (False,True):
  for mode in ('relro','norelro'):make(f'{page}-{old}-{mode}','exit',page,old,mode)
for n in ('check152','check154','bss'):make(n,n)
put('grid.json.gz',data)
