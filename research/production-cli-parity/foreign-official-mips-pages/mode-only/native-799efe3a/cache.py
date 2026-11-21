from contextlib import nullcontext
import argparse,gzip,hashlib,json,os,struct,subprocess,sys,tempfile
from pathlib import Path
d,repo=map(Path,sys.argv[1:]);h=lambda b:hashlib.sha256(b).hexdigest()
def run(*args):return subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
def reads(p):
 s=run('readelf','-SW',p).stdout.decode()
 return ['.note.nixos.ldcache' in s,h(p.read_bytes())]
def rc(r):return [r.returncode,r.stdout.decode(errors='replace'),r.stderr.decode(errors='replace')]
def provider(n):return gzip.decompress(subprocess.check_output(['git','-C',repo,'show',f'471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/{n}.gz']))
env=dict(os.environ);env.pop('LD_LIBRARY_PATH',None)
(d/'cache-run').mkdir()
with nullcontext(d/'cache-run') as temp:
 t=Path(temp);libs=t/'libs';libs.mkdir()
 for n in ['libfoo','libbar']:(libs/(n+'.so')).write_bytes(provider(n))
 source=(d/'fixtures/free.elf').read_bytes()
 q=d/'guest/usr/bin/qemu-mipsel-static';sysroot=d/'guest/cross-mips/prefix/usr/mipsel-linux-gnu'
 def guest(p):return rc(subprocess.run([q,'-L',sysroot,'-E','LD_LIBRARY_PATH='+str(libs),p],capture_output=True,env=env))
 genuine=t/'real';genuine.write_bytes(source.replace(b'/nonexistent\0',b'$ORIGIN/libs\0'));genuine.chmod(0o755)
 r=run(d/'reference','--build-resolution-cache',genuine);result=dict(build=rc(r),input=reads(genuine),originalGuest=guest(genuine))
 called=list(struct.iter_unpack('<8I',source[52:52+32*struct.unpack_from('<H',source,44)[0]]));note=next(x for x in called if x[0]==4)
 b=bytearray(source);raw=struct.pack('<III',6,16,0x63a86cb6)+b'NixOS\0\0\0'+bytes(16);b[note[1]:note[1]+len(raw)]=raw
 recognized=t/'recognized';recognized.write_bytes(b);recognized.chmod(0o755)
 for p,req in [(recognized,'/nonexistent'),(genuine,'$ORIGIN/libs')]:
  rows=[];result[p.name]=rows
  for editor in ['candidate','previous','reference']:
   for force in [True,False]:
    out=t/'emitted';out.write_bytes(b'sentinel');out.chmod(0o640)
    r=run(d/editor,*(['--force-rpath'] if force else []),'--set-rpath',req,'--output',out,p)
    item=dict(source=reads(p),sourceGuest=guest(p),editor=editor,force=force,process=rc(r),sentinel=out.read_bytes()==b'sentinel',outMode=oct(out.stat().st_mode&511))
    if r.returncode==0:
     runnable=t/'client';runnable.write_bytes(out.read_bytes());runnable.chmod(0o755)
     item.update(output=reads(out),guest=guest(runnable),identity=p.read_bytes()==out.read_bytes(),noteBytes=len(raw) if raw in out.read_bytes() else 0)
    rows.append(item)
(d/'cache.json').write_text(json.dumps(result,indent=2)+'\n')
