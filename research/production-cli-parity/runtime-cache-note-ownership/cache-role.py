"""Probe a real NixOS cache selected by PT_NOTE after only its section name changes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

p=argparse.ArgumentParser(description=__doc__)
for flag in ("cli","upstream","ppc","cached-requester","app","patched-loader","libc-dir"):
    p.add_argument("--"+flag,type=Path,required=True)
p.add_argument("--foreign-refuses-hidden",action="store_true")
p.add_argument("--host-invalidates-hidden",action="store_true")
args=p.parse_args()
cli,oracle,ppc,requester,app,loader,libdir=[v.resolve() for v in vars(args).values() if isinstance(v,Path)]
def sha(v):
    return hashlib.sha256(v).hexdigest()
def notes(data):
    order={"\1":"<","\2":">"}[chr(data[5])]
    def fields(fmt,pos):
        return struct.unpack_from(order+fmt,data,pos)
    assert data[4]==2
    off,=fields("Q",32)
    stride,count=fields("HH",54)
    headers=[fields("II6Q",off+i*stride) for i in range(count)]
    out=[]
    for kind,_,file,addr,_,length,_,align in headers:
        if kind!=4: continue
        # These real notes lie entirely in a readable affine file-backed PT_LOAD.
        assert align==4 and any(k==1 and perm&4 and f<=file and file+length<=f+n and addr==v+file-f for k,perm,f,v,_,n,_,_ in headers)
        pos=file
        while pos+12<=file+length:
            ns,ds,t=fields("III",pos)
            desc=pos+12+(ns+3)//4*4
            assert desc+ds<=file+length
            if t==0x63a86cb6 and data[pos+12:pos+12+ns]==b"NixOS\0":
                content=data[desc:desc+ds]
                assert content.endswith(b"\0\0")
                out.append(dict(file=file,address=addr,segment_size=length,descriptor_sha256=sha(content),pairs=content[:-2].decode().split("\0")))
            pos=desc+(ds+3)//4*4
    return out
canonical=b'.note.nixos.ldcache\0'
def hide(b):
    assert b.count(canonical)==1
    renamed=b.replace(canonical,b'.note.nixos.hidden0\0')
    order="<" if b[5]==1 else ">"
    sh=struct.unpack_from(order+"Q",b,40)[0]
    ents,_,idx=struct.unpack_from(order+"HHH",b,58)
    offset,size=struct.unpack_from(order+"QQ",b,sh+ents*idx+24)
    assert offset<=b.index(canonical) and b.index(canonical)+len(canonical)<=offset+size
    assert notes(renamed)==notes(b) and len(notes(b))==1
    return renamed
r={"inputs":{k:sha(v.read_bytes()) for k,v in vars(args).items() if isinstance(v,Path) and v.is_file()},"ppc":{},"native":{}}
env={"LC_ALL":"C","PATH":os.defpath}
with tempfile.TemporaryDirectory(prefix="nixos-note-") as tmp:
    wd=Path(tmp)
    def run(args,environment=env):
        return subprocess.run(args,cwd=wd,env=environment,capture_output=True,timeout=15)
    cached=wd/'cached'
    assert run([oracle,"--build-resolution-cache","--output",cached,ppc]).returncode==0
    hidden=wd/'hidden';hidden.write_bytes(hide(cached.read_bytes()))
    for name,src in [('canonical',cached),('renamed',hidden)]:
        for kind,tool in [('lean',cli),('C',oracle)]:
            dst=wd/(name+kind)
            job=run([tool,'--replace-needed','libtest.so','test.so','--output',dst,src])
            row=dict(source=sha(src.read_bytes()),source_notes=notes(src.read_bytes()),status=job.returncode,error=job.stderr.decode().strip())
            if job.returncode==0:
                assert run([oracle,'--print-needed',dst]).stdout==b'test.so\n'
                row.update(output=sha(dst.read_bytes()),target_notes=notes(dst.read_bytes()))
            else: assert not dst.exists()
            if kind=='lean':
                assert job.returncode==int(name=='canonical' or args.foreign_refuses_hidden)
                if name=='renamed' and job.returncode==0:assert row['source_notes']==row['target_notes']
            r['ppc'][name+'-'+kind]=row
    old=run([oracle,'--print-rpath',requester]).stdout.decode().strip()
    first,z=old.split(':')
    assert first.startswith('/nix/store/') and not (Path(first)/'libz.so.1').exists()
    removed=str(Path(z)/'libz.so.1')
    assert notes(requester.read_bytes())[0]['pairs']==['libz.so.1','='+removed]
    for kind in ('canonical','renamed'):
        case=wd/('native-'+kind);case.mkdir()
        shutil.copy2(app,case/'app')
        src=case/'source'
        src.write_bytes(hide(requester.read_bytes()) if kind=='renamed' else requester.read_bytes())
        dst=case/'librequest.so'
        assert run([cli,'--set-rpath',first,'--replace-needed','libz.so.1','libz.so.1','--output',dst,src]).returncode==0
        assert run([oracle,'--print-rpath',dst]).stdout.decode().strip()==first
        job=run([loader,'--inhibit-cache',case/'app'],{'LC_ALL':'C','LD_DEBUG':'libs','LD_LIBRARY_PATH':str(libdir)})
        debug=job.stderr.decode()
        hits=[v.strip().split(':',1)[-1].strip() for v in debug.splitlines() if 'trying cached file=' in v]
        hit = kind=='renamed' and not args.host_invalidates_hidden
        assert job.returncode==(0 if hit else 127)
        assert ('trying cached file='+removed in hits)==hit
        obs=job.stdout.decode().splitlines()
        if hit:assert obs==['value=1.3.2','provider='+removed]
        else:assert 'libz.so.1: cannot open shared object file' in debug
        r['native'][kind]=dict(source=sha(src.read_bytes()),output=sha(dst.read_bytes()),new_runpath=first,
                               notes=notes(dst.read_bytes()),exit=job.returncode,observations=obs,cache_hits=hits)
print(json.dumps(r,indent=2))
