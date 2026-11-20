"""Compare actual --remove-rpath results, DSO function results and unchanged output on refusal."""
import hashlib,json,os,struct,subprocess,sys
from pathlib import Path
base,new,fixtures,linkers,out=map(lambda a:Path(a).resolve(),sys.argv[1:])
out.mkdir(exist_ok=False)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def literal(src,guarded):
    got=list(map(int,subprocess.check_output([fixtures/'observer',src],text=True).split()))
    if guarded:
        b=src.read_bytes(); base=struct.unpack_from('<Q',b,32)[0]; stride,n=struct.unpack_from('<HH',b,54)
        rows=[struct.unpack_from('<II6Q',b,base+i*stride) for i in range(n)]
        [r]=[r for r in rows if r[0]==0x60000042]
        got.append(b[r[2]])
    return got
def linker(src):
    cmd=[sys.executable,Path(__file__).resolve().with_name('loaded.py'),str(src)]
    return json.loads(subprocess.check_output(cmd,text=True,env={**os.environ,'LD_LIBRARY_PATH':str(linkers)}))
cases={}
for guarded in [False,True]:
    for form in ['adjacent','match']:
        for kind in ['stripped','symbols']:
            name=form+'-'+kind+('.guarded' if guarded else '')+'.so'
            cases[name]=(fixtures/name,lambda p,g=guarded:literal(p,g))
for family in ['lld','bfd']:
    for kind in ['stripped','unstripped']:
        name=f'{family}-{kind}.so'; cases[name]=(linkers/name,linker)
rows=[]
for name,(src,read) in cases.items():
    original=sha(src); seen=read(src); r={'name':name,'source':original,'before':seen}
    for key,bin in [('d025',base),('2f7b',new)]:
        dst=out/(key+'-'+name);dst.write_bytes(b'sentinel')
        ret=subprocess.run([bin,'--remove-rpath','--output',dst,src],capture_output=True,text=True)
        s={'exit':ret.returncode,'error':ret.stderr.strip()};r[key]=s
        assert sha(src)==original
        if ret.returncode: assert dst.read_bytes()==b'sentinel'
        else:
            s['output']=sha(dst);s['after']=read(dst)
            s['printRpath']=subprocess.check_output([bin,'--print-rpath',dst]).decode()
    rows.append(r)
print(json.dumps({'binaries':{'d025':sha(base),'2f7b':sha(new)},'cases':rows},indent=2))
