from paired import *
import runpy,struct
a=r/'research/denotation/shared-index-choice/licensed-add/uniform-dispatch/priority/field-licenses/remaining-metadata/assignment'
m=runpy.run_path(str(a/'cases.py'))
w=d/'fields';w.mkdir();fix=m['BASE']['g'];source=(d/'original').read_bytes();list(fix['sources'](w))
res={}
sdk=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin'
l=d/'product/lean/.lake';env=os.environ|{'LEAN_PATH':str(l/'build/lib/lean')+':'+str(l/'packages/Cli/.lake/build/lib/lean')};roots=[]
def observer(f,addr):return sp.check_output([sys.executable,'-IS',a.parents[2]/'live.py',f,str(addr)],text=True).strip()
def info(f,addr):
 b=f.read_bytes();ph=[struct.unpack_from('<IIQQQQQQ',b,64+56*i) for i in range(struct.unpack_from('<H',b,56)[0])];dyn=next(t for t in ph if t[0]==2);rw=next(t for t in ph if t[:2]==(1,6));sec=fix['FIX']['sections'](b)['.dynamic'][2];stop=next(i for i in range(0,sec[5],16) if struct.unpack_from('<Q',b,sec[4]+i)[0]==0)+16
 return {'sha':h(b),'live':observer(f,addr),'rw':rw,'dynamic':dyn,'sectionExtent':sec[5],'stop':stop,'tail':b[sec[4]+stop:sec[4]+sec[5]].hex()}
for tag,addr in [('load_offset',128),('dynamic_offset',184),('dynamic_vaddr',192),('dynamic_paddr',200),('dynamic_filesz',208),('dynamic_memsz',216),('marked_slack',208),('payload_watch',32)]:
 src=w/(tag+'.src');data=bytearray(m['payload_watch'](source) if tag=='payload_watch' else m['BASE']['move'](source,addr))
 if tag=='marked_slack':
  f=fix['FIX']['sections'](data)['.dynamic'][2];data[f[4]+216:f[4]+224]=b'ELFslack'
 src.write_bytes(data);rec={'original':info(src,addr),'editors':{}};res[tag]=rec
 for lab,exe,opts in [('6ea',selected,[]),('upstream',kit.REFERENCE,[]),('candidate',ed,[]),('debug',ed,['--debug'])]:
  inp=src;pairs=[];rec['editors'][lab]=pairs
  for seq,arg in enumerate(['x','y']):
   dst=w/(tag+'-'+lab+str(seq));dst.write_bytes(b'sentinel');dst.chmod(0o640);t=dst.stat()
   q=sp.run([exe,*opts,'--add-rpath',arg,'--output',dst,inp],capture_output=True,text=True)
   item={'rc':q.returncode,'stdout':q.stdout,'stderr':q.stderr.replace(str(w),'$WORK'),'sha':suite.digest(dst)};pairs.append(item)
   if q.returncode:
    item['preserved']=dst.read_bytes()==b'sentinel' and t.st_mode==dst.stat().st_mode and t.st_mtime_ns==dst.stat().st_mtime_ns;assert item['preserved'];break
   item.update(info(dst,addr))
   if lab=='candidate':
    roots.append(inp.name+'='+dst.name)
    item['readers']=sp.check_output([sdk/'lean','--run',a/'Check.lean',inp,dst,arg],env=env,text=True).strip()
    if tag=='marked_slack':item['liveMarker']=sp.check_output([sys.executable,'-IS',a/'slack.py',dst],text=True).strip()
   inp=dst
 assert src.read_bytes()==data
 put('fields.json.gz',res)
f=a.parents[2]/'normal-native-6ea77debd/Roots.lean';p=sp.run([sdk/'lean','--run',f,*roots],cwd=w,env=env,text=True,capture_output=True);(o/'roots.txt').write_text(p.stdout+p.stderr);assert p.returncode==0
