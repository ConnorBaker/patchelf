from pathlib import Path
import hashlib, os, struct, subprocess, sys, tempfile
from contextlib import ExitStack
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[4]
sys.dont_write_bytecode=True
sys.path.insert(0,str(ROOT/'editor/tests'))
from comparison import upstream
stack=ExitStack()
import atexit
atexit.register(stack.close)
d=Path(stack.enter_context(tempfile.TemporaryDirectory(prefix='patchelf-owner-move-')))
base='18b26c364'
data=subprocess.check_output(['git','-C',ROOT,'archive',base,'editor'])
subprocess.run(['tar','xf','-','-C',d],input=data,check=True)
subprocess.run(['lake','build','patchelf'],cwd=d/'editor',check=True,stdout=sys.stderr)
lean=d/'editor/.lake/build/bin/patchelf'
assert hashlib.sha256(lean.read_bytes()).hexdigest()=='b75db648d92d36defec6c990f74a05c3441ebaad5a3bb00725ed4ab41120e03a'
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[d,d/'editor/.lake/build/lib/lean'])))
up=upstream(d)
(d/'Reback.lean').write_bytes((HERE.parent/'reback/Reback.lean').read_bytes())
subprocess.run(['lean','-DwarningAsError=true','-o','Reback.olean','Reback.lean'],cwd=d,env=env,check=True)

def cmd(*a,**kw):return subprocess.run(a,cwd=d,check=True,**kw)
from fixtures import build, table
build(d)

def observe(file, name, source, expected):
    original=table(source); data=file.read_bytes(); old=source.read_bytes()
    q=table(file); names=[]
    directory=struct.unpack_from('<Q',data,40)[0]
    stride=struct.unpack_from('<H',data,58)[0]
    pool=struct.unpack_from('<IIQQQQIIQQ',data,directory+stride*q[6])[4]
    for tag,idx in struct.iter_unpack('<QQ',data[q[4]:q[4]+q[5]]):
        if tag==0:break
        if tag in (29,15):names.append(data[pool+idx:data.index(0,pool+idx)])
    kept=(data[original[4]:original[4]+original[5]]==old[original[4]:original[4]+original[5]])
    assert names==([] if name=='original' else [b'providers'])
    if source.name=='guest':
        file.chmod(0o755)
        answer=subprocess.run([file],cwd=d).returncode
    else:
        script="""import ctypes as c,sys
try: pkg=c.CDLL(sys.argv[1])
except OSError: print('unresolved'); raise SystemExit
print(pkg.bound(),pkg.old_pointer())"""
        answer=tuple(subprocess.check_output([sys.executable,'-c',script,file],cwd=d,text=True,
                    env=dict(os.environ,LD_LIBRARY_PATH=search)).strip()
                     for search in ['',str(d/'providers')])
    assert (kept,answer)==expected, (source,name,kept,answer)
    print(source.name,name,'fixed bytes',kept,'section at',q[4],names,'package',answer,flush=True)

for typ in ['guest','package.so']:
    src=d/typ
    yes=('37 1','37 1')
    old=('unresolved','37 1')
    expected={
        'original':(True,0 if typ=='guest' else old),
        'ordinary':(False,29 if typ=='guest' else yes),
        'upstream':(False,90 if typ=='guest' else ('37 -1','37 -1')),
        'flag':(True,0 if typ=='guest' else ('37 0','37 0')),
        'named':(True,0 if typ=='guest' else old),
        'joint':(True,0 if typ=='guest' else ('37 0','37 0')),
        'backing':(True,yes)}
    for name in expected:
        out=d/(typ+'.'+name)
        if name=='original':out=src
        elif name in ('ordinary','upstream','flag'):
            prog=lean if name=='ordinary' else up
            args=[prog,*(['--no-clobber-old-sections'] if name=='flag' else []),
                  '--set-rpath','providers','--output',out,src]
            assert cmd(*args,capture_output=True).stdout==b''
            result=out.read_bytes()
            assert cmd(args[0],'--print-rpath',*args[1:],capture_output=True).stdout==b'\n'
            assert result==out.read_bytes() and cmd(prog,'--print-rpath',out,capture_output=True).stdout==b'providers\n'
        elif name=='backing':
            result=subprocess.run(['lean','--run',HERE/'Back.lean',src,out,'providers'],env=env,capture_output=True)
            if typ=='guest':
                assert result.returncode and b'requires one PT_DYNAMIC' in result.stderr and not out.exists()
                print(typ,name,'refused: requires one PT_DYNAMIC');continue
            result.check_returncode()
        else:cmd('lean','--run',HERE/'Compare.lean',name,src,out,'providers',env=env)
        if typ=='package.so' and name=='named':
            result=subprocess.run([lean,'--print-rpath',out],capture_output=True)
            assert result.returncode and b'DYNAMIC owners differ' in result.stderr
        observe(out,name,src,expected[name])
    out=d/'refusal';out.write_bytes(b'original')
    result=subprocess.run(['lean','--run',HERE/'Compare.lean','joint',src,out,'missing-fresh-path'],env=env,capture_output=True)
    assert result.returncode and b'edit also changes storage outside' in result.stderr and out.read_bytes()==b'original'
