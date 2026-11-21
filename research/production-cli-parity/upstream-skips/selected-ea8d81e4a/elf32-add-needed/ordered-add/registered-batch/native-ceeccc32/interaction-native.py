from pathlib import Path
import hashlib,json,subprocess as sp,os,shutil,sys,importlib.util,struct,tempfile
D=Path(__file__).parent;G=D/'grouped-inputs';W=D/'interaction';W.mkdir();sys.path.insert(0,str(D/'local/lean/tests/fixtures'));spec=importlib.util.spec_from_file_location('anchor',D/'local/lean/tests/fixtures/add-needed-anchor.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);h=lambda b:hashlib.sha256(b).hexdigest();commands={};actions={'remove-foo':(['--remove-needed','libfoo.so'],['libbar.so','libc.so.6']),'remove-bar':(['--remove-needed','libbar.so'],['libfoo.so','libc.so.6']),'replace':(['--replace-needed','libfoo.so','libbar.so'],['libbar.so','libbar.so','libc.so.6'])};files={}
for src in sorted((G/'data').glob('*.2')):
 original=src.read_bytes();anchor=m.compiled_address(original)
 for kind,(args,wanted)in actions.items():
  for label,tool in [('candidate',D/'native'),('previous',D/'previous')]:
   for existing in [False,True]:
    out=W/(src.name+'-'+kind+'-'+label+('-existing'if existing else'-missing'))
    if existing:out.write_bytes(b'SENTINEL');out.chmod(0o640);os.utime(out,ns=(10**9,10**9))
    r=sp.run([tool,*args,'--output',out,src],capture_output=True,text=True);assert src.read_bytes()==original
    assert r.returncode==0,(out.name,r.returncode,r.stderr);data=out.read_bytes();seen=m.observe(data,anchor);seen=[[x.decode()for x in xs]for xs in seen]
    if existing:assert out.stat().st_mode&0o777==0o640
    else:assert out.stat().st_mode&0o111
    if label=='candidate':assert seen==[wanted,wanted],(out.name,seen,wanted)
    else:assert seen[0]==wanted and seen[1]==['libbar.so','libfoo.so','libc.so.6'],(out.name,seen)
    commands[out.name]=dict(argv=args,source=h(original),output=h(data),status=r.returncode,stdout=r.stdout,stderr=r.stderr,wanted=wanted,current=seen[0],fixed=seen[1],bothRequested=seen==[wanted,wanted],mode=oct(out.stat().st_mode&0o777),existing=existing)
    if existing:files[out.name]=(out,seen,wanted)
guests={};runtime=D/'guestkit/cross-i386/prefix/usr/i686-linux-gnu/lib';q=D/'guestkit/usr/bin/qemu-i386-static'
with tempfile.TemporaryDirectory(prefix='ceec-interaction-guest-')as tmp:
 root=Path(tmp);pkg=root/'initial';pkg.mkdir();libs=pkg/'dependencies';libs.mkdir();shutil.copyfile(runtime/'ld-linux.so.2',pkg/'ld-linux.so.2');(pkg/'ld-linux.so.2').chmod(0o755);shutil.copyfile(runtime/'libc.so.6',libs/'libc.so.6')
 for place in ['initial','moved']:
  if place=='moved':n=root/'moved package';shutil.move(pkg,n);pkg=n;libs=pkg/'dependencies'
  for key,(file,seen,wanted)in files.items():
   app=pkg/'app';shutil.copyfile(file,app);app.chmod(0o755);text='_DYNAMIC '+' '.join(seen[1])+'\nPT_DYNAMIC '+' '.join(seen[0])+'\n';required=set(wanted)|({'libbar.so'}if'libfoo.so'in wanted else set())
   for missing in ['', 'libfoo.so','libbar.so']:
    for lib in ['libfoo.so','libbar.so']:
     p=libs/lib;p.unlink(missing_ok=True)
     if lib!=missing:shutil.copyfile(G/'data'/lib,p)
    for eager in [False,True]:
     r=sp.run([q,pkg/'ld-linux.so.2','--inhibit-cache','--library-path',libs,app],env={'LC_ALL':'C','PATH':'/usr/bin:/bin'}|({'LD_BIND_NOW':'1'}if eager else{}),capture_output=True,text=True,timeout=15);rc=127 if missing in required else 0
     assert r.returncode==rc,(key,missing,eager,r)
     if rc==0:assert r.stdout==text and not r.stderr,(key,r.stdout,text,r.stderr)
     else:assert not r.stdout and missing in r.stderr
     guests['/'.join(map(str,[key,place,missing,eager]))]=dict(status=r.returncode,stdout=r.stdout,stderr=r.stderr.replace(str(pkg),'$PKG'),correctObservation=rc==0 and seen==[wanted,wanted])
# Cache and noncoherent-role adversaries: exact diagnostics and transactional destinations.
def named_cache(b):
 shoff=struct.unpack_from('<I',b,32)[0];stride,n,idx=struct.unpack_from('<HHH',b,46);rows=[struct.unpack_from('<10I',b,shoff+i*stride)for i in range(n)];pool=rows[idx];p=b[pool[4]:pool[4]+pool[5]]
 return [p[r[0]:].split(b'\0',1)[0].decode(errors='backslashreplace')for r in rows if r[0]<len(p)and p[r[0]:].split(b'\0',1)[0]==b'.note.nixos.ldcache']
ref=Path.home()/'.cache/patchelf-research/retired-experiments/suite-native-parents-20261120/linked-inputs/direct/reference-patchelf';adversaries={}
for src in sorted((G/'adversaries').iterdir()):
 before=src.read_bytes()
 for operand in ['libfoo.so','libbar.so']:
  args=['--remove-needed',operand,'--add-needed',operand]
  for label,tool in [('candidate',D/'native'),('previous',D/'previous'),('upstream',ref)]:
   out=W/(src.name+'-'+operand+'-'+label);out.write_bytes(b'SENTINEL');out.chmod(0o640);os.utime(out,ns=(10**9,10**9));r=sp.run([tool,*args,'--output',out,src],capture_output=True,text=True);assert src.read_bytes()==before;data=out.read_bytes()
   if r.returncode:assert data==b'SENTINEL'and out.stat().st_mode&0o777==0o640 and out.stat().st_mtime_ns==10**9
   row=dict(status=r.returncode,stdout=r.stdout,stderr=r.stderr,source=h(before),output=h(data),unchanged=data==before,sentinel=data==b'SENTINEL',sourceNamedCache=named_cache(before))
   if not r.returncode:row['outputNamedCache']=named_cache(data)
   if src.name=='genuine-cache'and label=='candidate':assert r.returncode==1 and 'cached input requires cache invalidation'in r.stderr
   if src.name=='genuine-cache'and label=='upstream':assert r.returncode==0 and named_cache(before)and not named_cache(data)
   adversaries[out.name]=row
result=dict(native=h((D/'native').read_bytes()),previous=h((D/'previous').read_bytes()),commands=commands,guests=guests,adversaries=adversaries,scope='24 actual standalone publications from same two-ADD originals; candidate repairs both readers, c5 keeps stale fixed list;144 actual stock guest outcomes;18 adversarial commands distinguish safe refusal and upstream genuine named-cache invalidation')
(D/'interaction-native.json').write_text(json.dumps(result,indent=2)+'\n');print('PASS',len(commands),'publications',len(guests),'stockguest outcomes',len(adversaries),'adversarial commands')
