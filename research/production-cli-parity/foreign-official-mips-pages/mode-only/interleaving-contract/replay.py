"""Compare two output representations for one fixed original and normal SET."""
from pathlib import Path
import gzip,hashlib,json,os,struct,sys,subprocess,shutil
d,repo,guest=map(Path,sys.argv[1:])
def data(ref):return gzip.decompress(subprocess.check_output(['git','-C',repo,'show',ref]))
f='c72091d7:research/production-cli-parity/foreign-official-mips-pages/mode-only/native-799efe3a/fixtures/'
pkg='471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/'
sha=lambda b:hashlib.sha256(b).hexdigest();req=b'$ORIGIN/libs'
b=data(f+'free.elf.gz');assert b.count(b'/nonexistent\0')==1
source=d/'source';source.write_bytes(b.replace(b'/nonexistent\0',req+b'\0'));source.chmod(0o755)
q=guest/'usr/bin/qemu-mipsel-static';sysroot=guest/'cross-mips/prefix/usr/mipsel-linux-gnu'
def process(args):
 p=subprocess.run(args,capture_output=True,env={k:v for k,v in os.environ.items() if k not in ['LD_LIBRARY_PATH','LD_PRELOAD','QEMU_SET_ENV']});return [p.returncode,p.stdout.decode(errors='replace'),p.stderr.decode(errors='replace')]
def load(p):
 tree=d/'install';libs=tree/'libs';libs.mkdir(parents=True);shutil.copyfile(p,tree/'main');(tree/'main').chmod(0o755)
 for n in ['libfoo','libbar']:(libs/(n+'.so')).write_bytes(data(pkg+n+'.gz'))
 def run():return process([q,'-L',sysroot,tree/'main'])
 r={'originalPlace':run()};m=d/'moved';tree.rename(m);tree=m;libs=m/'libs';r['relocated']=run();foo=data(f+'provider.elf.prepared.gz').replace(b'/nonexistent\0',b'$ORIGIN'.ljust(13,b'\0'));(libs/'libfoo.so').write_bytes(foo);r['ownProviderPath']=run();(libs/'libbar.so').unlink();r['barWithdrawn']=run();shutil.rmtree(tree);return r
def inspect(b):
 ph=struct.unpack_from('<I',b,28)[0];sh=struct.unpack_from('<I',b,32)[0];ps=[struct.unpack_from('<8I',b,ph+32*i) for i in range(struct.unpack_from('<H',b,44)[0])];ss=[struct.unpack_from('<10I',b,sh+40*i) for i in range(struct.unpack_from('<H',b,48)[0])]
 va=lambda n:next(s[1]+n-s[2] for s in ps if s[0]==1 and s[2]<=n<s[2]+s[4]);dynamic=next(s for s in ss if s[1]==6);pd=next(s for s in ps if s[0]==2)
 def rows(off,rva):
  rs=[];idx=off
  while (k:=struct.unpack_from('<I',b,idx)[0]):
   rs.append((idx,k,struct.unpack_from('<I',b,idx+4)[0]));idx+=8
  pool=ss[dynamic[6]][4] if rva is None else va(next(n for i,k,n in rs if k==5))
  active=[[k,b[pool+n:b.index(0,pool+n)].decode()] for i,k,n in rs if k in (1,14,15,29)]
  i,k,v=next(r for r in rs if r[1]==0x70000035);debug=[i,v,(pd[2]+i-va(pd[2])+v)%2**32]
  return dict(full=active,kept=[r for r in active if r[0] not in (15,29)],paths=[r for r in active if r[0] in (15,29)],debug=debug,terminator=idx,count=len(rs),hasPosflag=any(k==0x6ffffdfd for _,k,_ in rs))
 return [rows(dynamic[4],None),rows(va(pd[2]),pd[2])]
def label(path):
 b=path.read_bytes();return dict(sha=sha(b),size=len(b),roles=inspect(b),printNeeded=process([d/'editor','--print-needed',path]),printPath=process([d/'editor','--print-rpath',path]),guest=load(path))
sel=d/'selected';a=process([d/'editor','--set-rpath',req.decode(),'--output',sel,source]);assert a[0]==0,a
base=sel.read_bytes();src=source.read_bytes();assert [i for i,(x,y) in enumerate(zip(src,base)) if x!=y]==[556];assert struct.unpack_from('<IIII',base,548)[::2]==(1,29)
alt=d/'permuted';alt.write_bytes(base[:548]+base[556:564]+base[548:556]+base[564:]);alt.chmod(0o755)
bad=d/'reversed-needed';bad.write_bytes(base[:540]+base[548:556]+base[540:548]+base[556:]);bad.chmod(0o755)
r=dict(source=label(source),selected=label(sel),permuted=label(alt),reversedNeededRoles=inspect(bad.read_bytes()),command=a,changed=[i for i,(x,y) in enumerate(zip(base,alt.read_bytes())) if x!=y],editorSHA=sha((d/'editor').read_bytes()),qemuSHA=sha(q.read_bytes()))
for n in ['selected','permuted']:
 x=r[n];assert [v[0] for v in x['guest'].values()]==[127,127,46,127]
 for original,after in zip(r['source']['roles'],x['roles']):
  assert not after['hasPosflag'] and original['debug']==after['debug'] and original['count']==after['count'] and original['terminator']==after['terminator']
  assert original['kept']==after['kept'] and after['paths']==[[29,req.decode()]]
  assert ([[29 if k==15 else k,s] for k,s in original['full']]==after['full'])==(n=='selected')
assert r['selected']['printPath']==r['permuted']['printPath'] and r['selected']['printNeeded']==r['permuted']['printNeeded'];assert r['selected']['roles'][1]['kept']!=r['reversedNeededRoles'][1]['kept']
(d/'result.json').write_text(json.dumps(r,indent=2)+'\n')
