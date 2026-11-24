"""Introduce a second feasible readable segment and compare independent next commands."""
from pathlib import Path
import json,struct,subprocess as sp,sys,os,shutil,hashlib
import examples as ex
def filehash(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def query(p,nix):
    if not nix:return ex.probe(p,False)
    c='import ctypes as c,sys; print(c.CDLL(sys.argv[1]).png_access_version_number())'
    return int(sp.check_output([sys.executable,'-c',c,p]))
def modified(src,p):
    b=bytearray(src.read_bytes());o,=struct.unpack_from('<Q',b,32);k,n=struct.unpack_from('<HH',b,54)
    ps=[struct.unpack_from('<II6Q',b,o+k*i) for i in range(n)]
    loads=[p for p in ps if p[0]==1]; ix=next(i for i,p in enumerate(ps) if p[0]==0x6474e551)
    pool=ex.layout(src)['base']
    flags=next(p[1] for p in loads if p[2]<=pool<p[2]+p[5])
    f=(len(b)+65535)//65536*65536; v=(max(p[3]+p[6] for p in loads)+131071)//65536*65536
    struct.pack_into('<II6Q',b,o+k*ix,1,flags,f,v,v,64,64,65536)
    b.extend(bytes(f+4096-len(b)));p.write_bytes(b)
def main(w):
  rows=[]
  for label,src,nix in [('gnu',w/'gnu/first.so',False),('nix',Path('/nix/store/6prhznz9mhn4021ag2wmx9vn8ssckin5-libpng-apng-1.6.59/lib/libpng16.so.16'),True)]:
    dst=(w/'gnu' if not nix else w/'nix')/('two-'+label+'.so')
    modified(src,dst)
    r={'label':label,'pristine':filehash(src),'augmented':filehash(dst),'value':query(dst,nix),'outputs':[]}
    path=ex.layout(dst)['value']
    wanted=path+':/longer-new-unused-directory-for-a-package-consumer'
    for mode in ['selected-cross','with-tails','reverse-tails','fresh-only']:
        first=dst.parent/('stage-'+mode+'.so')
        def invoke(args,inp,out):
            p=sp.run([w/mode,*args,'--output',out,inp],capture_output=True)
            if p.returncode:return {'rc':p.returncode,'error':p.stderr.decode().strip()}
            b=out.read_bytes(); flags=[]
            o,=struct.unpack_from('<Q',b,40);k,n=struct.unpack_from('<HH',b,58)
            sh=[struct.unpack_from('<IIQQQQIIQQ',b,o+k*i) for i in range(n)];dy=next(s for s in sh if s[1]==6)
            for tag,v in struct.iter_unpack('<QQ',b[dy[4]:dy[4]+dy[5]]):
                if tag==0:break
                if tag==0x6ffffffb:flags.append(v)
            return dict(rc=0,sha=filehash(out),base=ex.layout(out)['base'],size=len(b),path=ex.layout(out)['value'],flags1=flags,value=query(out,nix),cacheName=b'.note.nixos.ldcache\0' in b)
        obj={'mode':mode,'first':invoke(['--set-rpath',wanted],dst,first)}
        if not obj['first']['rc']:
            for op in ['--build-resolution-cache','--no-default-lib']:
                obj[op]=invoke([op],first,first.parent/'later.so')
        print(label,mode,obj['first'].get('base'),[(k,v['rc']) for k,v in obj.items() if isinstance(v,dict)],flush=True)
        r['outputs'].append(obj)
    rows.append(r)
  (w/'orders.json').write_text(json.dumps(rows,indent=2)+'\n')
if __name__=='__main__':main(Path.cwd())
