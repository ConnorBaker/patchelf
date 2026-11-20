from pathlib import Path
import subprocess as sp,struct,json,hashlib,argparse,os,importlib.util,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
for n in ['editor','upstream','assembler','linker','cc','lean','lean-path','out']:p.add_argument('--'+n,required=True)
a=p.parse_args();W=Path(a.out).resolve();W.mkdir();E=Path(a.editor).resolve();U=Path(a.upstream).resolve()
ROOT=HERE.parents[1]
FIX=ROOT/'linked-path-extent-recovery/a2/declared-symbols'
MAPPED=HERE.parent/'public-symbol-choice/mapped-paths'
ADVANCE=HERE.parent/'leading-symbol-alias/advance.py'
D=W/'sources';D.mkdir();A=D/'app'
# Existing generator invokes conventional names. Isolate explicit selected tools.
tools=W/'tools';tools.mkdir()
for name,target in [('as',a.assembler),('ld',a.linker),('cc',a.cc)]: (tools/name).symlink_to(Path(target).resolve())
os.environ['PATH']=str(tools)+os.pathsep+os.defpath
spec=importlib.util.spec_from_file_location('fixtures',FIX/'fixtures.py');mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod);mod.build(D)
assert hashlib.sha256((D/'base.so').read_bytes()).hexdigest()=='fd989666f9f83459c83cffe0fcfb766d2ac559c7ef810a1798a0d1ea14a1fc3f'

H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def run(args):
 p=sp.run(list(map(str,args)),capture_output=True,timeout=20);return dict(argv=list(map(str,args)),exit=p.returncode,stdout=p.stdout.decode(errors='replace'),stderr=p.stderr.decode(errors='replace'))
def obs(p):
 b=p.read_bytes();ph,sh=struct.unpack_from('<QQ',b,32);pe,pn,se,sn=struct.unpack_from('<HHHH',b,54)
 ps=[struct.unpack_from('<II6Q',b,ph+i*pe)for i in range(pn)];ss=[struct.unpack_from('<IIQQQQIIQQ',b,sh+i*se)for i in range(sn)]
 dy=next(x for x in ps if x[0]==2); ds=next(x for x in ss if x[1]==6)
 def rows(off,n):
  out=[]
  for x in range(off,off+n-15,16):
   t,v=struct.unpack_from('<QQ',b,x)
   if not t:return out
   out.append([t,v])
  raise Exception('no stop')
 rr=rows(dy[2],dy[5]);sr=rows(ds[4],ds[5]);pool=ss[ds[6]];pb=b[pool[4]:pool[4]+pool[5]]
 def txt(n):return pb[n:pb.index(0,n)].decode(errors='replace')
 strings=[[t,txt(v)] for t,v in rr if t in [1,14,15,29,0x7ffffffd,0x7fffffff,0x7ffffffa,0x7ffffffb,0x6ffffefc]]
 return dict(sha=H(p),size=len(b),native=run([A,p]),printed=run([E,'--print-rpath',p]),runtime=rr,section=sr,orderedStrings=strings,nonpath=[r for r in rr if r[0]not in[15,29]],nonpathStrings=[r for r in strings if r[0]not in[15,29]])
result=dict(editor=dict(path=str(E),sha=H(E)),app=dict(path=str(A),sha=H(A)),cases=[])
for name in ['runtime-live','page-shadow','aligned-shadow','disjoint','page-same','same-spelling','same-empty']:
 src=D/(name+'.so');before=obs(src);old=before['printed']['stdout'].strip()
 for label,flags,text in [('same',[],old),('stored',[],'libactual-observed-version.so.1'),('fresh',[],'/new'),('add',['--add-rpath'],'/new'),('force-same',['--force-rpath'],old),('force-fresh',['--force-rpath'],'/new')]:
  out=W/(name+'-'+label+'.so');command=run([E,*flags,'--set-rpath' if '--add-rpath'not in flags else '--add-rpath',text,'--output',out,src]) if '--add-rpath'not in flags else run([E,'--add-rpath',text,'--output',out,src])
  rec=dict(case=name,variant=label,request=text,source=str(src),sourceObservation=before,command=command)
  if command['exit']==0:
   rec['output']=obs(out); rec['sourceUnchanged']=H(src)==before['sha'];rec['nonpathOrderSame']=rec['output']['nonpath']==before['nonpath'];rec['nonpathStringsSame']=rec['output']['nonpathStrings']==before['nonpathStrings']
   repeat=W/(out.stem+'-repeat.so');rec['repeat']=run([E,*(['--force-rpath']if label.startswith('force')else[]),'--set-rpath',text,'--output',repeat,out]);rec['repeatObservation']=obs(repeat)if repeat.exists()else None
   if label.startswith('force'):
    rev=W/(out.stem+'-reverse.so');rec['reverse']=run([E,'--set-rpath',text,'--output',rev,out]);rec['reverseObservation']=obs(rev)if rev.exists()else None
  result['cases'].append(rec)
advance=run([sys.executable,ADVANCE,D/'aligned-shadow.so',A,E,U,W/'advance'])
assert advance['exit']==0,advance
(W/'advance.stdout').write_text(advance['stdout'])
for src in [W/'advance/owners']:
 before=obs(src)
 for label,text in [('same','/independent/sufficiently/long/lookup/path'),('stored','libactual-observed-version.so.1'),('fresh','/new')]:
  out=W/('owners-'+label+'.so');r=run([E,'--force-rpath','--set-rpath',text,'--output',out,src]);result['cases'].append(dict(case='owners',variant=label,source=str(src),sourceObservation=before,request=text,command=r,output=obs(out)if out.exists()else None))

# Independent original RPATH source; only mode word changes, reserved zero unchanged.
b=bytearray((D/'aligned-shadow.so').read_bytes());ph=struct.unpack_from('<Q',b,32)[0]
dyn=next(struct.unpack_from('<Q',b,ph+i*56+8)[0] for i in range(struct.unpack_from('<H',b,56)[0])if struct.unpack_from('<I',b,ph+i*56)[0]==2)
assert struct.unpack_from('<Q',b,dyn)[0]==29;struct.pack_into('<Q',b,dyn,15)
rpath=W/'original-rpath.so';rpath.write_bytes(b);result['reverseOriginal']=[]
for label,text in [('same','/independent/sufficiently/long/lookup/path'),('different','/new')]:
 out=W/('original-rpath-'+label+'.so');cmd=run([E,'--set-rpath',text,'--output',out,rpath])
 result['reverseOriginal'].append(dict(request=text,source=obs(rpath),command=cmd,output=obs(out)if out.exists()else None))
result['ownersRepeat']=[]
for label,text in [('same','/independent/sufficiently/long/lookup/path'),('stored','libactual-observed-version.so.1'),('fresh','/new')]:
 src=W/('owners-'+label+'.so');out=W/('owners-'+label+'-repeat.so');cmd=run([E,'--force-rpath','--set-rpath',text,'--output',out,src])
 result['ownersRepeat'].append(dict(variant=label,command=cmd,observation=obs(out)if out.exists()else None,byteExact=src.read_bytes()==out.read_bytes()if out.exists()else False))
# Reuse shared sorted four-way generator and native mapped-path client.
MD=W/'mapped';MD.mkdir();r=run([sys.executable,MAPPED/'make.py',D/'base.so',MD]);assert r['exit']==0,r
client=W/'path';r=run([a.cc,'-Wall','-Wextra','-Werror',MAPPED/'path.c','-ldl','-o',client]);assert r['exit']==0,r
result['mapped']=[]
for editor,label in [(E,'lean878'),(U,'upstream')]:
 for src in sorted(MD.glob('p?m?.so')):
  before=H(src)
  for mode,args in [('remove',['--remove-rpath']),('set',['--set-rpath','/new'])]:
   out=W/(label+'-'+src.stem+'-'+mode+'.so');cmd=run([editor,*args,'--output',out,src])
   result['mapped'].append(dict(editor=label,source=src.name,sourceSha=before,operation=mode,original=run([client,src]),command=cmd,targetSha=H(out)if out.exists()else None,mapped=run([client,out])if out.exists()else None,printed=run([editor,'--print-rpath',out])if out.exists()else None))
   assert H(src)==before
# Run SAME existing per-page reader over selected accepted files.
files=[D/'aligned-shadow.so',W/'aligned-shadow-force-same.so',W/'aligned-shadow-force-fresh.so',W/'advance/owners',W/'owners-fresh.so']
env={'PATH':os.environ['PATH'],'LC_ALL':'C','LEAN_PATH':a.lean_path}
q=sp.run([a.lean,'--run',FIX/'PageNames.lean',*map(str,files)],env=env,capture_output=True,timeout=120)
result['pageReader']=dict(exit=q.returncode,stdout=q.stdout.decode(errors='replace'),stderr=q.stderr.decode(errors='replace'));assert q.returncode==0,result['pageReader']
result['tools']={n:dict(sha=H(Path(v)),version=run([v,'--version']))for n,v in [('editor',a.editor),('upstream',a.upstream),('assembler',a.assembler),('linker',a.linker),('cc',a.cc),('lean',a.lean)]}
result['sources']={str(f.relative_to(ROOT)):H(f)for f in [Path(__file__),ADVANCE,FIX/'fixtures.py',FIX/'min.s',FIX/'app.c',FIX/'PageNames.lean',MAPPED/'make.py',MAPPED/'path.c']}
# Replace only known input/output/tool roots; never capture the process environment.
text=json.dumps(result,indent=2)+'\n'
for old,new in sorted([(str(W),'WORK'),(str(ROOT),'RESEARCH'),(a.lean_path,'LEAN_PATH'),*[(str(Path(v).resolve()),n.upper())for n,v in [('editor',a.editor),('upstream',a.upstream),('assembler',a.assembler),('linker',a.linker),('cc',a.cc),('lean',a.lean)]]],key=lambda x:len(x[0]),reverse=True):text=text.replace(old,new)
(W/'report.json').write_text(text)
print(json.dumps(dict(primary=len(result['cases']),accepted=sum(x['command']['exit']==0 for x in result['cases']),mapped=len(result['mapped']),pageReader=q.returncode,reportSha=hashlib.sha256(text.encode()).hexdigest())))
