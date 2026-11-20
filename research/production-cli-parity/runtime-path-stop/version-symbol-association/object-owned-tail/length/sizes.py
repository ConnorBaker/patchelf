import hashlib,json,struct,subprocess,sys
from pathlib import Path
base,editor,work=map(lambda s: Path(s).resolve(),sys.argv[1:])
work.mkdir()
for name in ("old","new"):
    (work/name).symlink_to(base/name, target_is_directory=True)
b=(base/'cases/declared/tail-different.so').read_bytes()
def h(data): return hashlib.sha256(data).hexdigest()
code="""import ctypes,sys
lib=ctypes.CDLL(sys.argv[1])
print(lib.answer(),bytes((ctypes.c_ubyte*int(sys.argv[2])).in_dll(lib,'second_need')).hex())"""
def observe(p,n):
    a=subprocess.run([sys.executable,'-c',code,p,str(n)],text=True,capture_output=True,check=True)
    return a.stdout.strip()
rows=[]
for n in [2,4,5,8,9,12,16,24,32,48,64,72,73,74,75,76,77,78,79,80]:
    src=bytearray(b)
    for row in [0x240+3*24,0x10040+25*24]: struct.pack_into('<Q',src,row+16,n)
    f=work / f'input-{n}.so';f.write_bytes(src)
    out=work / f'edited-{n}.so';out.write_bytes(b'marker')
    before=observe(f,n)
    q=subprocess.run([editor,'--set-rpath','$ORIGIN/new','--output',out,f],text=True,capture_output=True)
    result=dict(n=n,original=h(src),before=before,rc=q.returncode,diagnostic=q.stderr.strip())
    if q.returncode==0:
        result.update(after=observe(out,n),output=h(out.read_bytes()))
        p=subprocess.run(['readelf','-dW',out],text=True,capture_output=True,check=True)
        result['version_va']=next(t.split()[-1] for t in p.stdout.splitlines() if '(VERSYM)' in t)
    else: assert out.read_bytes()==b'marker'
    rows.append(result)
print(json.dumps(rows,indent=2))
