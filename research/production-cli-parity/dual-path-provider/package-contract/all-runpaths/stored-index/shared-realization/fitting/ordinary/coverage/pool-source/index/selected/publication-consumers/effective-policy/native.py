"""Compare two encodings of eager binding in real provider contexts, before any workload."""
import ctypes as C
import hashlib
import json
import os
from pathlib import Path
import resource
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
DYNAMIC=runpy.run_path(str(HERE.parent.parent/'check-soname-suffix.py'))['dynamic']
PREVIOUS=runpy.run_path(str(HERE.parent/'replay.py'))
PACKAGE=runpy.run_path(str(HERE.parent/'package.py'))

def sha(data):return hashlib.sha256(data).hexdigest()

def alter(data, redundant):
    b=bytearray(data)
    row,_,_=DYNAMIC(b)
    _,word,value=row(0x6ffffffb)
    _,_,direct=row(24)
    assert word==1 and value!=direct
    struct.pack_into('<Q',b,value,0)
    if not redundant:
        assert not any(tag==30 for tag,_,_ in rows(b))
        struct.pack_into('<QQ',b,direct-8,30,0)
    return b

def rows(data):
    pos,=struct.unpack_from('<Q',data,32)
    stride,total=struct.unpack_from('<HH',data,54)
    phdrs=[struct.unpack_from('<IIQQQQQQ',data,pos+i*stride) for i in range(total)]
    [dyn]=[h for h in phdrs if h[0]==2]
    out=[]
    for i in range(dyn[2],dyn[2]+dyn[5],16):
        tag,val=struct.unpack_from('<QQ',data,i)
        if tag==0:break
        out.append((tag,val,i+8))
    return out

def plt_cells(data):
    row,_,_=DYNAMIC(data)
    table=row(23)[1]
    assert row(20)[1]==7 and row(2)[1]==48
    # Both selected layouts retain a LOAD with these exact relative file/VA coordinates.
    phoff,=struct.unpack_from('<Q',data,32);stride,n=struct.unpack_from('<HH',data,54)
    hdrs=[struct.unpack_from('<IIQQQQQQ',data,phoff+i*stride) for i in range(n)]
    [origin]=[h[2]+table-h[3] for h in hdrs if h[0]==1 and h[3]<=table and table+48<=h[3]+h[5]]
    result=[]
    for off in [origin,origin+24]:
        address,info,_=struct.unpack_from('<QQq',data,off)
        assert info&0xffffffff==1026
        result.append(address)
    return result

def child(path):
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    assert not PACKAGE['mapped'](path.name)
    before=PACKAGE['mapped']('libpthread.so.0')
    libc=C.CDLL(None)
    assert libc.prctl(4,0,0,0,0)==0
    ptr=C.c_void_p
    libc.dlopen.argtypes=[C.c_char_p,C.c_int];libc.dlopen.restype=ptr
    handle=libc.dlopen(os.fsencode(path),os.RTLD_LAZY|os.RTLD_LOCAL)
    assert handle
    link=ptr();libc.dlinfo.argtypes=[ptr,C.c_int,ptr]
    assert libc.dlinfo(handle,2,C.byref(link))==0
    base=ptr.from_address(link.value).value
    class Info(C.Structure):
        _fields_=[('filename',C.c_char_p),('base',ptr),('symbol',C.c_char_p),('address',ptr)]
    libc.dladdr.argtypes=[ptr,C.POINTER(Info)]
    def target(relative):
        address=ptr.from_address(base+relative).value
        if not address:return None
        info=Info()
        assert libc.dladdr(address,C.byref(info))
        return [Path(os.fsdecode(info.filename)).name,address-info.base,
                info.symbol.decode() if info.symbol else None]
    cells=plt_cells(path.read_bytes())
    jump=[target(cell) for cell in cells]
    pthread=target(PACKAGE['coordinates'](path)['slot'])
    lib=C.CDLL(None,handle=handle)
    version=lib.ZSTD_versionNumber()
    size=C.c_size_t
    raw=b'pkg ELF example'*1000
    out=C.create_string_buffer(len(raw));back=C.create_string_buffer(len(raw))
    lib.ZSTD_compress.argtypes=[ptr,size,ptr,size,C.c_int];lib.ZSTD_compress.restype=size
    lib.ZSTD_decompress.argtypes=[ptr,size,ptr,size];lib.ZSTD_decompress.restype=size
    count=lib.ZSTD_compress(out,len(out),raw,len(raw),3)
    assert count==33 and lib.ZSTD_decompress(back,len(back),out,count)==len(raw) and back.raw==raw
    [provider]=PACKAGE['mapped']('libpthread.so.0')
    return dict(before=len(before),provider=str(provider),jumps=jump,pthread=pthread,version=version,
                decompressed=len(raw),sha256=sha(back.raw))

def run(original,editor,system,artifacts):
    original,editor,system=map(Path,(original,editor,system));image=original.read_bytes()
    assert sha(image)==PREVIOUS['INSTALLED']
    result={}
    with tempfile.TemporaryDirectory(prefix='patchelf-effective-policy-') as tmp:
        t=Path(tmp)
        if editor.suffix=='.zst':
            native=t/'patchelf';subprocess.run(['zstd','-dq',editor,'-o',native],check=True);native.chmod(0o755)
        else:native=editor
        assert sha(native.read_bytes())=='1c02bc1a2362f6d6af0de094bce1b7c07e9cd2b78dd2c7ce35f25ae788736f85'
        pkg=t/'pkg';lib=pkg/'plugins/libzstd.so.1';private=pkg/'lib/libpthread.so.0'
        lib.parent.mkdir(parents=True);private.parent.mkdir()
        def edit(b):
            src=t/'src';dst=t/'dst';src.write_bytes(b)
            subprocess.run([native,'--force-rpath','--set-rpath','$ORIGIN/../lib','--output',dst,src],check=True)
            return dst.read_bytes()
        ref=json.loads((HERE.parent/'default-provider.json').read_text())
        for offset in (40,43):
            source=PREVIOUS['enroll_header_byte'](PREVIOUS['zero_comment'](original),offset)
            normal=edit(source);assert sha(normal)==ref['cases'][f'{offset}-actual']['sha256']
            # A separate supported original and its actual output realize the same byte change.
            changed_source=alter(source,True)
            stripped=edit(changed_source);assert stripped==alter(normal,True)
            if artifacts:
                (artifacts/f'{offset}-original').write_bytes(source)
                nodeflib=bytearray(normal)
                _,word,cell=DYNAMIC(nodeflib)[0](0x6ffffffb)
                struct.pack_into('<Q',nodeflib,cell,word|0x800)
                assert sha(nodeflib)==ref['cases'][f'{offset}-forged']['sha256']
                (artifacts/f'{offset}-NODEFLIB').write_bytes(nodeflib)
            for label,payload in [('actual',normal),('redundant-now-cleared',stripped),('all-eager-markers-cleared',alter(normal,False))]:
                if artifacts:
                    (artifacts/f'{offset}-{label}').write_bytes(payload)
                lib.write_bytes(payload)
                item=dict(file=sha(payload),source=sha(source),readings={})
                if label=='redundant-now-cleared':item['changed_original_sha']=sha(changed_source)
                for context in ('default','private','resident'):
                    env={'LC_ALL':'C'}
                    if context=='private':shutil.copyfile(system,private)
                    if context=='resident':env['LD_PRELOAD']=str(system)
                    q=subprocess.run([sys.executable,'-IS',__file__,'child',lib],env=env,capture_output=True,text=True,timeout=12)
                    if q.returncode and not (label=='all-eager-markers-cleared' and q.returncode==-11 and q.stdout):
                        raise RuntimeError((q.returncode,q.stderr))
                    observed=json.loads(q.stdout)
                    observed['exit']=q.returncode
                    assert Path(observed['provider']).samefile(private if context=='private' else system)
                    assert observed['before']==int(context=='resident')
                    observed['provider']='private' if context=='private' else 'system'
                    item['readings'][context]=observed
                    private.unlink(missing_ok=True)
                result[f'{offset}-{label}']=item
            for context in ('default','private','resident'):
                a=result[f'{offset}-actual']['readings'][context]
                b=result[f'{offset}-redundant-now-cleared']['readings'][context]
                c=result[f'{offset}-all-eager-markers-cleared']['readings'][context]
                assert a==b and a['pthread']==c['pthread'] and a['jumps']!=c['jumps']
    return dict(glibc=os.confstr('CS_GNU_LIBC_VERSION'),machine=os.uname().machine,provider_source_sha=sha(system.read_bytes()),cases=result)

if __name__=='__main__':
    if sys.argv[1]=='child':print(json.dumps(child(Path(sys.argv[2]))),flush=True)
    else:print(json.dumps(run(*sys.argv[1:4],Path(sys.argv[4]) if len(sys.argv)>4 else None),indent=2))
