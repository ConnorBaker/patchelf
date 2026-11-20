"""Supply original split store, proven qualifier imports, matching editor and Nix scanner."""
from pathlib import Path
import argparse,ctypes,hashlib,json,os,resource,struct,subprocess,sys
parser=argparse.ArgumentParser()
for name in ('original','supplied-result','reordered','interior','providers','alternate','lean','imports','editor','scanner','role-reader','out'):
    parser.add_argument('--'+name,type=Path,required=True)
args=parser.parse_args()
for k,p in vars(args).items():setattr(args,k,p.resolve())
here=Path(__file__).resolve().parent
args.out.mkdir()
os.chdir(args.out)
Path('providers').symlink_to(args.providers)
def run(command,env=None):
    p=subprocess.run(command,text=True,capture_output=True,env=env,timeout=180)
    return [p.returncode,p.stdout,p.stderr]
def lean(source,*xs):
    return run([args.lean,'-j1','-DwarningAsError=true','--run',source,*xs],dict(os.environ,LEAN_PATH=str(args.imports)))
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def ok(result):assert result[0]==0,result;return result[1]
def edit(src,dst):
    Path(dst).write_bytes(b'sentinel\n')
    return run([args.editor,'--force-rpath','--set-rpath','$ORIGIN/providers','--output',dst,src])
key='sdfjjsa4m5m5pddbg7qqd7zymszfpnm3-libseccomp-2.6.1-lib'
def scan(p):return ok(run([args.scanner,p,key])).splitlines()
def guest(p):
    return run([sys.executable,'-c','import ctypes,sys;d=ctypes.CDLL(sys.argv[1]);print(d.answer(),d.second_need())',str(Path(p).resolve())],dict(os.environ,LD_LIBRARY_PATH=str(args.alternate)))
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
src=args.original.read_bytes()
assert sha(args.original)=='55444970cf04f83865aeec71fbc237ca0879b2bed9b7bbc9108ad47d6de429f3'
def setword(name,index,fmt,val):
    b=bytearray(src);struct.pack_into(fmt,b,index,val);Path(name).write_bytes(b)
ph=struct.unpack_from('<Q',src,32)[0]
sh=struct.unpack_from('<Q',src,40)[0]
assert struct.unpack_from('<Q',src,ph+5*56+48)[0]==65536
assert struct.unpack_from('<I',src,sh+7*64+40)[0]==5
setword('bad-congruence.so',ph+5*56+48,'<Q',2**24)
for name,value in [('distinct.so',18),('self.so',7)]:setword(name,sh+7*64+40,'<I',value)
reports={}
for name in ['bad-congruence','distinct','self']:
    result=edit(name+'.so',name+'.out')
    reports[name]={'source':sha(name+'.so'),'editor':result,'output':sha(name+'.out'),'sentinel':Path(name+'.out').read_bytes()==b'sentinel\n'}
reports['qualifier']=ok(lean(here/'Inspect.lean',args.original,args.reordered,args.interior,'bad-congruence.so','distinct.so','self.so'))
ok(lean(here/'Alternative.lean','distinct.so','lower.so'))
reports['selfLower']=lean(here/'Alternative.lean','self.so','unreachable.so')
assert reports['selfLower'][0]!=0 and not Path('unreachable.so').exists()
ok(lean(here/'Reencode.lean',args.supplied_result,'reencoded.so'))
reports['versions']=ok(lean(here/'Versions.lean','distinct.so','distinct.out','lower.so'))
reports['compare']=ok(lean(args.role_reader,'distinct.so','distinct.out','lower.so'))
reports['reencodedCompare']=ok(lean(args.role_reader,args.original,'reencoded.so'))
assert reports['compare'].count('Except.ok ()') == 2
assert 'i386 mapping extends past its backing file' in reports['reencodedCompare']
reports['native']={name:guest(name) for name in ['distinct.so','distinct.out','lower.so','self.so','reencoded.so']}
reports['scan']={str(p):scan(p) for p in [args.original,args.supplied_result,'distinct.so','distinct.out','lower.so']}
reports['sourceDigests']={p:sha(p) for p in ['distinct.so','distinct.out','lower.so','self.so','bad-congruence.so','reencoded.so']}
reports['editorSHA']=sha(args.editor)
assert reports['native']['distinct.so'][:2]==[0,'71 99\n']
for p in ['distinct.out','lower.so']:assert reports['native'][p][:2]==[0,'35 99\n']
assert reports['native']['reencoded.so'][0]==-7
assert reports['native']['self.so'][:2]==[0,'71 99\n']
assert reports['scan']['distinct.out']==[key] and reports['scan']['lower.so']==[]
assert reports['bad-congruence']['sentinel'] and reports['self']['sentinel']
assert reports['sourceDigests']['lower.so']=='8b5d9610756349cf5b69550adf25c47247ff4fa5d3d77d58f6aa0e379f7ef096'
Path('report.json').write_text(json.dumps(reports,indent=2)+'\n')
