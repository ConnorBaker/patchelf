"""Generate the GNU AArch64 duplicate-path package and read the actual selected provider."""
from pathlib import Path
import ctypes, hashlib, json, os, runpy, struct, subprocess, sys
def make(fitted,work):
    work.mkdir(parents=True,exist_ok=True)
    runpy.run_path(str(fitted/'inputs.py'))['make'](work)
    source=bytearray((work/'watched').read_bytes())
    source[340]=33
    struct.pack_into('<QQ',source,440,29,30)
    struct.pack_into('<QQ',source,552,15,8)
    struct.pack_into('<QQ',source,568,1,1)
    output=work/'main.so'
    output.write_bytes(source);output.chmod(0o755)
    for directory,n in [('original/long',35),('sampled',99)]:
        p=work/directory/'_start';p.parent.mkdir(parents=True,exist_ok=True)
        subprocess.run(['cc','-shared','-nostdlib','-fPIC','-xc','-','-Wl,-soname,_start','-o',p],
                       input=f'int packaged_provider(void) {{return {n};}}',text=True,check=True)
    return output
def observe(path):
    source=path.read_bytes()
    phoff=struct.unpack_from('<Q',source,32)[0]
    n=struct.unpack_from('<H',source,56)[0]
    headers=[struct.unpack_from('<IIQQQQQQ',source,phoff+56*i) for i in range(n)]
    dynamic=next(p for p in headers if p[0]==2)
    rows=[]
    for j in range(dynamic[2],dynamic[2]+dynamic[5],16):
        tag,v=struct.unpack_from('<QQ',source,j)
        if tag==0:break
        rows.append((tag,v))
    addr=next(v for t,v in rows if t==5)
    load=next(p for p in headers if p[0]==1 and p[3]<=addr<p[3]+p[5])
    off=load[2]+addr-load[3]
    strings=[(t,v,source[off+v:source.index(0,off+v)].decode()) for t,v in rows if t in (1,14,15,29)]
    lib=ctypes.CDLL(str(path.resolve())); fn=lib.packaged_provider
    class Info(ctypes.Structure):
        _fields_=[('file',ctypes.c_char_p),('base',ctypes.c_void_p),('symbol',ctypes.c_char_p),('address',ctypes.c_void_p)]
    info=Info();assert ctypes.CDLL(None).dladdr(ctypes.cast(fn,ctypes.c_void_p),ctypes.byref(info))
    vis=next(s for t,_,s in strings if t==14)
    also=ctypes.CDLL(vis,mode=os.RTLD_NOLOAD|os.RTLD_NOW)
    assert ctypes.cast(also.sampled,ctypes.c_void_p).value==ctypes.cast(lib.sampled,ctypes.c_void_p).value
    member=ctypes.string_at(ctypes.cast(lib._start,ctypes.c_void_p),96)
    return dict(rows=strings,dladdr=info.file.decode(),provider=fn(),object=hashlib.sha256(member).hexdigest(),
                linux=subprocess.run([str(path.resolve())],capture_output=True).returncode,
                size=len(source),sha=hashlib.sha256(source).hexdigest())
if __name__=='__main__': print(json.dumps(observe(Path(sys.argv[1]))))
