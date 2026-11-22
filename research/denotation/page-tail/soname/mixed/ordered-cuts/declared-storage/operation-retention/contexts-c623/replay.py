import os,sys,hashlib,struct as st,json,subprocess as sp
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import tempfile,gzip,shutil
p=Path(__file__).resolve().parent
tmp=tempfile.TemporaryDirectory()
d=Path(tmp.name)
for f in ['orig160','orig176','long-directory-name']:
 path=d/'pkg'/('lib' if f=='long-directory-name' else 'bin')/f
 path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(gzip.decompress((p/(f+'.gz')).read_bytes()));path.chmod(0o755)
(d/'MainOnly.lean').write_text('import Patchelf.Main\n')
lean=os.environ['LEAN']
request='$ORIGIN/../lib/long-directory-name'
add=['--add-needed',request]
options={'bare':add,'debug':['--debug']+add,'print':['--print-needed']+add,'printLast':add+['--print-needed'],'nosort':['--no-sort']+add,'page4':['--page-size','4096']+add,'page64':['--page-size','65536']+add,'abi':add+['--set-os-abi','linux'],'soname':add+['--set-soname','libsample.so'],'absentRemove':['--remove-needed','absent.so']+add}
env={k:v for k,v in os.environ.items() if not k.startswith('LD_') and k!='PATCHELF_DEBUG'}
env['LEAN_PATH']=os.environ['LEAN_PATH']
def run(cmd):
 p=sp.run(cmd,stdout=sp.PIPE,stderr=sp.PIPE,env=env,timeout=30)
 return dict(rc=p.returncode,out=p.stdout.decode(errors='backslashreplace'),err=p.stderr.decode(errors='backslashreplace'))
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def read(f):
 return dict(sha=sha(f),exec=run([f])['rc'],export=run([sys.executable,'-IS','-c',"""import ctypes,sys,json
x=ctypes.CDLL(sys.argv[1]);q={}
for name,size in (('_start',1),('sampled',1),('package_observation',4)):
 try:q[name]=bytes((ctypes.c_ubyte*size).in_dll(x,name)).hex()
 except ValueError:q[name]=None
print(json.dumps(q))""",f]),dynamic=[line.strip() for line in run(['readelf','-Wd',f])['out'].splitlines() if any(i in line for i in ('(NEEDED)','(RPATH)','(RUNPATH)','(SONAME)'))])
b=d/'pkg/bin';old=b/'orig160';zero=b/'zero-custom';z=bytearray(old.read_bytes())
assert st.unpack_from('<Q',z,0xf0+24+16)[0]==1
st.pack_into('<Q',z,0xf0+24+16,0);zero.write_bytes(z);zero.chmod(0o755)
def case(t):
 orig,label,args=t;target=b/(orig.name+'-check-'+label);target.write_bytes(b'preexisting-selector');target.chmod(0o755)
 before=sha(target);ret=run([lean,'--run',d/'MainOnly.lean',*args,'--output',target,orig]);return [orig.name,label,args,ret,sha(target)==before,read(target) if ret['rc']==0 else None]
data={'candidate':'c623bb2f50e5ba82911df922b152750afa3a4fb1','sources':{x.name:read(x) for x in [old,zero,b/'orig176']},'provider':sha(d/'pkg/lib/long-directory-name')}
jobs=[(o,n,a) for o in (old,zero,b/'orig176') for n,a in options.items()]
with ThreadPoolExecutor(6) as pool:data['cases']=list(pool.map(case,jobs))
(d/'result.json').write_text(json.dumps(data,indent=2)+'\n')
for name,label,args,ret,same,x in data['cases']:print(name,label,ret['rc'],x and x['exec'],x and x['export']['out'].strip(),same,ret['out'].strip(),ret['err'][-80:].strip())

# Change only LDRB's unsigned twelve-bit offset to point at the exported nominal zero-size object.
file=b/'zero-code';zz=bytearray(z);off=0x168
ins=st.unpack_from('<I',zz,off)[0];assert ins==0x39600020 and (ins>>10)&0xfff==2048
st.pack_into('<I',zz,off,(ins&~(0xfff<<10))|(0x238<<10));file.write_bytes(zz);file.chmod(0o755)
entries=[case((file,n,options[n])) for n in ['bare','debug','page4','soname']]
env['PATCHELF_DEBUG']='1'
entry=case((old,'env-debug',add))
(d/'code.json').write_text(json.dumps(dict(source=read(file),cases=entries,envDebug=entry),indent=2)+'\n')
print(read(file))
for n,label,a,ret,unchanged,out in entries+[entry]:print(label,ret['rc'],out and out['exec'],out and out['export']['out'],unchanged)

got=[json.loads((d/k).read_text().replace(str(d),'$WORK')) for k in ('result.json','code.json')]
assert got==json.loads(gzip.decompress((p/'observations.json.gz').read_bytes()))
