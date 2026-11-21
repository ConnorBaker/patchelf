from pathlib import Path
import subprocess as sp,json,hashlib,tarfile,os,tempfile,shutil
D=Path(__file__).parent;S=D/'standalone';h=lambda b:hashlib.sha256(b).hexdigest();rows={}
for name in ['base','pathless','duplicate','onesite','samepool','pathless-split']:
 bs=(S/(name+'.src')).read_bytes()
 for ed in ['candidate','previous']:
  out=S/(name+'.'+ed);out.write_bytes(b'SENTINEL');out.chmod(0o640);os.utime(out,ns=(10**9,10**9));r=sp.run([D/('native'if ed=='candidate'else'previous'),'--replace-needed','libchoice.so','foo.so','--output',out,S/(name+'.src')],capture_output=True);data=out.read_bytes()
  assert (S/(name+'.src')).read_bytes()==bs
  if ed=='candidate':assert r.returncode==0 and data==(S/(name+'.normal')).read_bytes(),(name,r.stderr)
  if r.returncode:assert data==b'SENTINEL'and out.stat().st_mode&0o777==0o640 and out.stat().st_mtime_ns==10**9
  rows[name+'/'+ed]=dict(status=r.returncode,stdout=r.stdout.decode(),stderr=r.stderr.decode(),output=h(data),source=h(bs),mode=oct(out.stat().st_mode&0o777))
T=D/'terminal-cache';I=T/'inputs';I.mkdir()
with tarfile.open(T/'inputs.tar.gz')as t:t.extractall(I,filter='data')
expected=json.loads((T/'normal-bytes.json').read_text());normal={}
for name in ['original','split','disjoint','coherent-29','partial-29']:
 for new in ['VER_2','other.so']:
  for ed in ['candidate','previous']:
   dest=T/(name+'-'+new+'.'+ed);dest.write_bytes(b'sentinel');dest.chmod(0o640);bs=(I/name).read_bytes();r=sp.run([D/('native'if ed=='candidate'else'previous'),'--replace-needed','libchoice.so',new,'--output',dest,I/name],capture_output=True)
   assert r.returncode==0 and h(dest.read_bytes())==expected[name+'-'+new+'.normal'],(name,new,ed,r.stderr)
   assert (I/name).read_bytes()==bs
   normal[name+'/'+new+'/'+ed]=dict(status=r.returncode,stdout=r.stdout.decode(),stderr=r.stderr.decode(),output=h(dest.read_bytes()),source=h(bs))
guests={};q=D/'guestkit/usr/bin/qemu-i386-static';ld=D/'guestkit/cross-i386/prefix/usr/i686-linux-gnu/lib/ld-linux.so.2'
with tempfile.TemporaryDirectory(prefix='standalone-guest-')as temp:
 root=Path(temp)
 for name in ['pathless','pathless-split','duplicate']:
  w=root/name;w.mkdir();(w/'lib').mkdir();shutil.copyfile(ld,w/'lib/ld-linux.so.2');deps=w/'dependencies';shutil.copytree(S/'a',deps)
  for place in ['initial','relocated']:
   if place=='relocated':next=root/(name+' moved');shutil.move(w,next);w=next;deps=w/'dependencies'
   for phase in ['original','candidate']:
    app=w/'lib/app';shutil.copyfile(S/(name+('.src'if phase=='original'else'.candidate')),app);app.chmod(0o755)
    for withdraw in [False,True]:
     foo=deps/'foo.so'
     if withdraw:foo.unlink()
     else:shutil.copyfile(S/'a/foo.so',foo)
     for eager in [False,True]:
      r=sp.run([q,'-L',w,'-E','LD_LIBRARY_PATH='+str(deps),*(['-E','LD_BIND_NOW=1']if eager else[]),app],capture_output=True,timeout=10);want=35 if phase=='original' else 127 if withdraw else 88
      assert r.returncode==want and not r.stdout,(name,place,phase,withdraw,eager,r.returncode,r.stderr)
      if want!=127:assert not r.stderr
      guests['/'.join(map(str,[name,place,phase,withdraw,eager]))]=dict(status=r.returncode,stdout=r.stdout.decode(),stderr=r.stderr.decode().replace(str(w),'$PKG'))
(D/'standalone-native.json').write_text(json.dumps(dict(six=rows,normalCache=normal,guests=guests,injected='not a normal CLI input/stage;2ccaab9 VM helper discriminator recorded separately'),indent=2)+'\n');print('PASS12standalone source controls,20normal cache commands,48lazy/eager installed+moved+withdrawal guest runs')
