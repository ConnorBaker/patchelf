from pathlib import Path
import subprocess as sp,json,hashlib,os,tempfile,shutil
D=Path(__file__).parent;A=D/'add';expected=json.loads((A/'expected.json').read_text());h=lambda b:hashlib.sha256(b).hexdigest();requests={'one':['libfoo.so'],'pair':['libfoo.so','libbar.so'],'reverse':['libbar.so','libfoo.so'],'repeated':['libfoo.so','libbar.so','libfoo.so'],'same':['libfoo.so','libfoo.so']};rows={}
for src in sorted((A/'files').iterdir()):
 for kind,names in requests.items():
  for ed in ['candidate','previous']:
   out=A/(src.name+'-'+kind+'.'+ed);out.write_bytes(b'SENTINEL');out.chmod(0o640);os.utime(out,ns=(10**9,10**9));before=src.read_bytes();argv=sum([['--add-needed',n]for n in names],[])+['--output',str(out),str(src)];r=sp.run([D/('native'if ed=='candidate'else'previous'),*argv],capture_output=True);data=out.read_bytes();assert src.read_bytes()==before
   if ed=='candidate':assert r.returncode==0 and h(data)==expected[src.name+'-'+kind],(src.name,kind,r.returncode,r.stderr,h(data))
   if r.returncode:assert data==b'SENTINEL'and out.stat().st_mode&0o777==0o640 and out.stat().st_mtime_ns==10**9
   else:assert out.stat().st_mode&0o777==0o640
   rows[src.name+'/'+kind+'/'+ed]=dict(argv=argv[:-2]+['DEST',src.name],status=r.returncode,stdout=r.stdout.decode(),stderr=r.stderr.decode(),output=h(data),source=h(before),mode=oct(out.stat().st_mode&0o777),mtime_ns=out.stat().st_mtime_ns)
# Additional already-present request on the exact two compiled clients.
for name in ['client','stripped']:
 src=A/'files'/name;out=A/(name+'-libc.candidate');r=sp.run([D/'native','--add-needed','libc.so.6','--output',out,src],capture_output=True);assert r.returncode==0;rows[name+'/libc/candidate']=dict(status=0,stdout=r.stdout.decode(),stderr=r.stderr.decode(),output=h(out.read_bytes()),source=h(src.read_bytes()))
guests={}
with tempfile.TemporaryDirectory(prefix='b192-stock-guest-')as temp:
 root=Path(temp)
 for name in ['client','stripped']:
  w=root/name;w.mkdir();(w/'lib').mkdir();deps=w/'dependencies';deps.mkdir()
  for lib in ['ld-linux.so.2','libc.so.6']:shutil.copyfile(A/'runtime'/lib,w/'lib'/lib)
  for place in ['initial','relocated']:
   if place=='relocated':n=root/(name+' moved');shutil.move(w,n);w=n;deps=w/'dependencies'
   for kind in ['original',*requests,'libc']:
    app=w/'lib/app';source=A/'files'/name if kind=='original'else A/(name+'-'+kind+'.candidate');shutil.copyfile(source,app);app.chmod(0o755);names=[]if kind=='original'else['libc.so.6']if kind=='libc'else requests[kind];wanted=sorted(set(names))+['libc.so.6'];stdout=('_DYNAMIC '+' '.join(wanted)+'\nPT_DYNAMIC '+' '.join(wanted)+'\n').encode()
    for missing in ['none','libfoo.so','libbar.so']:
     for lib in ['libfoo.so','libbar.so']:
      p=deps/lib;p.unlink(missing_ok=True)
      if missing!=lib:shutil.copyfile(A/'providers'/lib,p)
     for eager in [False,True]:
      r=sp.run([A/'qemu','-L',w,'-E','LD_LIBRARY_PATH='+str(deps),*(['-E','LD_BIND_NOW=1']if eager else[]),app],capture_output=True,timeout=15);required=set(names)|({'libbar.so'} if 'libfoo.so' in names else set());want=127 if missing in required else 0
      assert r.returncode==want,(name,place,kind,missing,eager,r.returncode,r.stderr)
      if want==0:assert r.stdout==stdout and not r.stderr,(name,place,kind,r.stdout,stdout,r.stderr)
      else:assert not r.stdout and (missing+':').encode()in r.stderr
      guests['/'.join(map(str,[name,place,kind,missing,eager]))]=dict(status=r.returncode,stdout=r.stdout.decode(),stderr=r.stderr.decode().replace(str(w),'$PKG'))
r=dict(native=h((D/'native').read_bytes()),previous=h((D/'previous').read_bytes()),commands=rows,guests=guests,scope='25 requested native ADDs per editor plus2candidate already-libc; stock loader, stock libc; original/compiled-stripped,installed/moved,lazy/eager,and independentfoo/bar withdrawal')
(D/'add-native.json').write_text(json.dumps(r,indent=2)+'\n');print('PASS25candidate+25selected+2already-libc native commands and168stock guest invocations')
