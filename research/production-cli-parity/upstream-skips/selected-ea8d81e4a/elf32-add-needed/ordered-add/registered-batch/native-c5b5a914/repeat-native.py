from pathlib import Path
import hashlib,json,subprocess as sp,os,shutil,importlib.util,sys,struct,tempfile
D=Path(__file__).parent;I=D/'repeat-inputs';S=D/'repeat-native';S.mkdir(exist_ok=True);O=S/'series';O.mkdir(exist_ok=True);h=lambda b:hashlib.sha256(b).hexdigest();expected=json.loads((I/'min-guest.json').read_text());fixtures=D/'local/lean/tests/fixtures';sys.path.insert(0,str(fixtures));spec=importlib.util.spec_from_file_location('anchor',fixtures/'add-needed-anchor.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);commands={};refusals={};sizes={}
for name in ['ordinary','add-needed-anchor','add-needed-anchor-stripped']:
 original=I/'data'/name;raw=original.read_bytes();programs=m.Image(raw).programs;anchor=m.only([p for p in programs if p[0]==2])[2];prev=original;sizes[name]=[]
 for j in range(1,9):
  source=prev.read_bytes();out=O/(name+'.'+str(j));out.write_bytes(b'SENTINEL');out.chmod(0o640);names=(['libfoo.so','libbar.so']*4)[:j];r=sp.run([D/'native','--add-needed',names[-1],'--output',out,prev],capture_output=True);assert r.returncode==0,(name,j,r.stderr);assert prev.read_bytes()==source;data=out.read_bytes();want=list(reversed([x.encode()for x in names]))+[b'libc.so.6'];observed=m.observe(data,anchor);assert observed==(want,want),(name,j,observed,want);assert h(data)==expected[out.name][1],(out.name,h(data),expected[out.name][1]);assert out.stat().st_mode&0o777==0o640
  sizes[name].append(len(data));commands[out.name]=dict(operand=names[-1],source=h(source),output=h(data),size=len(data),status=r.returncode,stdout=r.stdout.decode(),stderr=r.stderr.decode(),mode=oct(out.stat().st_mode&0o777),headerNames=[x.decode()for x in observed[0]],fixedOriginalNames=[x.decode()for x in observed[1]])
  if j==1:
   for operand in ['libfoo.so','libbar.so']:
    for existing in [False,True]:
     target=S/(name+'-'+operand+('-existing'if existing else'-missing'));target.unlink(missing_ok=True)
     if existing:target.write_bytes(b'SENTINEL');target.chmod(0o640);os.utime(target,ns=(10**9,10**9))
     r0=sp.run([D/'previous','--add-needed',operand,'--output',target,out],capture_output=True);assert r0.returncode==1 and b'insertion splits existing backing'in r0.stderr,(name,operand,r0.returncode,r0.stderr);assert out.read_bytes()==data
     if existing:assert target.read_bytes()==b'SENTINEL'and target.stat().st_mode&0o777==0o640 and target.stat().st_mtime_ns==10**9
     else:assert not target.exists()
     refusals[target.name]=dict(status=r0.returncode,stdout=r0.stdout.decode(),stderr=r0.stderr.decode(),existing=existing)
  prev=out
 assert sizes[name][-1]==dict(ordinary=8068,**{'add-needed-anchor':8184,'add-needed-anchor-stripped':7872})[name]
# Execute actual native outputs using the stock guest and installed/withdrawn providers.
guests={};q=I/'guest/usr/bin/qemu-i386-static';runtime=I/'guest/cross-i386/prefix/usr/i686-linux-gnu/lib'
with tempfile.TemporaryDirectory(prefix='c5b5-repeat-guest-')as t:
 root=Path(t);pkg=root/'initial';pkg.mkdir();libs=pkg/'dependencies';libs.mkdir()
 for lib in ['ld-linux.so.2','libc.so.6']:shutil.copyfile(runtime/lib,pkg/lib)
 (pkg/'ld-linux.so.2').chmod(0o755);shutil.copyfile(runtime/'libc.so.6',libs/'libc.so.6')
 for place in ['initial','moved']:
  if place=='moved':n=root/'moved package';shutil.move(pkg,n);pkg=n;libs=pkg/'dependencies'
  for file in sorted(O.iterdir()):
   name,j=file.name.rsplit('.',1);j=int(j);app=pkg/'app';shutil.copyfile(file,app);app.chmod(0o755);names=' '.join(reversed((['libfoo.so','libbar.so']*4)[:j]))+' libc.so.6';wanted=(f'_DYNAMIC {names}\nPT_DYNAMIC {names}\n'if name.startswith('add')else'Hello World\n')
   for missing in ['', 'libfoo.so','libbar.so']:
    for lib in ['libfoo.so','libbar.so']:
     p=libs/lib;p.unlink(missing_ok=True)
     if lib!=missing:shutil.copyfile(I/'data'/lib,p)
    for eager in [False,True]:
     env={'LC_ALL':'C','PATH':'/usr/bin:/bin'}|({'LD_BIND_NOW':'1'}if eager else{});r=sp.run([q,pkg/'ld-linux.so.2','--inhibit-cache','--library-path',libs,app],capture_output=True,text=True,env=env,timeout=15);assert r.returncode==(127 if missing else 0),(file.name,place,missing,eager,r)
     if missing:assert missing in r.stderr and not r.stdout
     else:assert r.stdout==wanted and not r.stderr,(file.name,r.stdout,wanted,r.stderr)
     guests['/'.join(map(str,[place,file.name,missing,eager]))]=dict(status=r.returncode,stdout=r.stdout,stderr=r.stderr.replace(str(pkg),'$PKG'))
result=dict(native=h((D/'native').read_bytes()),previous=h((D/'previous').read_bytes()),commands=commands,b192SecondCalls=refusals,eightStepSizes=sizes,guests=guests,scope='24 actual normal native edits; both real header/fixed-original readers; exact source-qualified outputs;12 old-native second-call refusals;288 stock guest installed/withdrawn lazy/eager initial/moved')
(D/'repeat-native.json').write_text(json.dumps(result,indent=2)+'\n');print('PASS',len(commands),'normal outputs;',len(refusals),'b192 second-call refusals;',len(guests),'stock guest outcomes;',sizes)
