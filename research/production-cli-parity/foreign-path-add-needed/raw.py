import argparse, hashlib, json, os, struct, subprocess
from pathlib import Path

p=argparse.ArgumentParser()
for k in ('editor','oracle','packages','guest','client390','clientarm','out'):
    p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args()
a.out.mkdir()
def run(args):
    r=subprocess.run([os.fsencode(x) for x in args],capture_output=True,timeout=60)
    return [r.returncode,r.stdout.hex(),r.stderr.decode(errors='backslashreplace')]
def digest(b):return hashlib.sha256(b).hexdigest()
def observe(b):
    fmt='<' if b[5]==1 else '>'
    wide=b[4]==2; w=8 if wide else 4
    def word(o):return int.from_bytes(b[o:o+w],'little' if fmt=='<' else 'big')
    base=word(32 if wide else 28)
    step,n=struct.unpack_from(fmt+'HH',b,54 if wide else 42)
    headers=[]
    for i in range(n):
        j=base+i*step
        headers.append((struct.unpack_from(fmt+'I',b,j)[0],word(j+(8 if wide else 4)),word(j+(16 if wide else 8)),word(j+(32 if wide else 16))))
    _,off,_,size=next(x for x in headers if x[0]==2)
    active=[]
    for j in range(off,off+size,2*w):
        tag=word(j)
        if not tag:break
        active.append((tag,word(j+w)))
    va=next(v for k,v in active if k==5)
    count=next(v for k,v in active if k==10)
    _,o,x,_=next(h for h in headers if h[0]==1 and h[2]<=va and va+count<=h[2]+h[3])
    pool=b[o+va-x:o+va-x+count]
    return [(k,pool[v:pool.index(0,v)]) for k,v in active if k in (1,14,15,29)]
rec=[]
for arch,triple,loader,client in [('armhf','arm-linux-gnueabihf','ld-linux-armhf.so.3',a.clientarm),('s390x','s390x-linux-gnu','ld64.so.1',a.client390)]:
    g=a.guest/arch/'usr/lib'/triple
    src=a.packages/arch/'usr/lib'/triple/'libz.so.1.3.1'
    before=src.read_bytes()
    for kind,rawpath,rawlib,force,response in [
      ('literal',b'$ORIGIN/lib\xff',b'lib\xff.so',False,False),
      ('force-response',b'$ORIGIN/lib\xff',b'lib\xff.so',True,True),
      ('empty-path',b'',b'libcase.so',False,False),
      ('counted-path',b'$ORIGIN/case\0retained-tail',b'libcase.so',False,True),
      ('counted-library',b'$ORIGIN/case',b'libcase.so\0retained-tail',False,True)]:
        for order in ('path-first','needed-first'):
          for label,exe in [('candidate',a.editor),('upstream',a.oracle)]:
            d=a.out/(arch+'-'+kind+'-'+order+'-'+label);d.mkdir()
            if response:
                f=d/'path';f.write_bytes(rawpath);n=d/'lib';n.write_bytes(rawlib)
                pathArg=b'@'+os.fsencode(f); libArg=b'@'+os.fsencode(n)
            else:pathArg=rawpath;libArg=rawlib
            visible=rawpath.split(b'\0')[0]; lib=rawlib.split(b'\0')[0]
            provider=d if not visible else Path(os.fsdecode(os.fsencode(d)+b'/'+visible.removeprefix(b'$ORIGIN/')))
            provider.mkdir(exist_ok=True)
            alias=Path(os.fsdecode(os.fsencode(provider)+b'/'+lib));alias.symlink_to(g/'libm.so.6')
            dst=d/'libz.so.1';sent=b'sentinel';dst.write_bytes(sent)
            pp=[b'--set-rpath',pathArg];nn=[b'--add-needed',libArg]
            args=([b'--force-rpath'] if force else [])+(pp+nn if order=='path-first' else nn+pp)
            answer=run([exe,*args,'--output',dst,src]); b=dst.read_bytes()
            r={'arch':arch,'case':kind,'order':order,'editor':label,'status':answer,'unchanged_dest':b==sent}
            if answer[0]==0:
                seen=observe(b);r['roles']=[[k,v.hex()] for k,v in seen];r['sha256']=digest(b)
                assert (1,lib) in seen and (14,b'libz.so.1') in seen, r
                if visible:assert ((15 if force else 29),visible) in seen,r
                if kind.startswith('counted'):r['counted_storage']=(rawpath+b'\0' in b and rawlib+b'\0' in b)
                q=a.guest/'usr/bin'/('qemu-'+('arm' if arch=='armhf' else 's390x')+'-static')
                guest=[q,g/loader,'--inhibit-cache','--library-path',str(d)+':'+str(g),client]
                if arch=='armhf':guest.extend([dst,'libz.so.1'])
                r['guest']=run(guest);assert r['guest'][0]==0,r
                alias.unlink()
                r['withheld']=run(guest);assert r['withheld'][0]!=0,r
            else:assert b==sent,r
            assert before==src.read_bytes()
            rec.append(r)
(a.out/'raw.json').write_text(json.dumps(rec,indent=2)+'\n')
