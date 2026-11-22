from pathlib import Path
import re,argparse,hashlib,gzip,os,json,struct,subprocess,tarfile,concurrent.futures,sys
def sha(b):return hashlib.sha256(b).hexdigest()
r=Path.cwd();s=Path(sys.argv[1]);mode=sys.argv[2];d=s/(mode+'Cases');d.mkdir(exist_ok=True)
sdk=Path(sys.argv[3])
p=Path(__file__).resolve().parents[2]
def member(a,n):
    with tarfile.open(a) as t: return t.extractfile(n).read()
version=r/'research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/export-lookup/world.tar.gz'
provider=r/'research/production-cli-parity/provider-name-retention/fixtures.tar.gz'
srcs={}
for n in ['safe2.so','alias2.so','alias4.so']:srcs[n]=member(version,n)
for n in ['one','6ffffefc.mapped','6ffffefc.linked','6ffffefc.both','7ffffffd.mapped','ppc','amd64']:srcs[n]=member(provider,n)
b=srcs['safe2.so'];assert b[4:6]==b'\x01\x01'
def word(b,p,x):return b[:p]+struct.pack('<I',x)+b[p+4:]
def row(b,t):return next(i for i in range(0x2f78,0x2f78+8*12,8) if struct.unpack_from('<I',b,i)[0]==t)
srcs['declared-only']=word(word(b,row(b,0x6ffffffc),21),row(b,0x6ffffffd),21)
srcs['wrong-count']=word(b,row(b,0x6ffffffd)+4,2)
srcs['wrong-count-unsupported']=word(srcs['wrong-count'],row(b,14),0x6ffffdfd)
srcs['verdaux-alias']=word(b,456+20,14)
for name in ['12','36','37','40']:srcs[name]=member(p/'subjects.tar.xz',name+'/src')
for n,x in srcs.items():(d/n).write_bytes(x)
(s/'Public.lean').write_text('import Patchelf.Main\n')
env=os.environ|{'LEAN_PATH':str(Path(sys.argv[4]) if mode=='old' else s/'lib')}
def run(cmd):
    q=subprocess.run([sdk/'lean','--run',*cmd],cwd=s,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    return q.returncode,q.stdout.decode().replace(str(d)+'/', '')
def action(n):
    if n in ['12','36','37','40']:argv=['--force-rpath','--set-rpath','$ORIGIN/../lib']
    elif n in ['one','6ffffefc.mapped','6ffffefc.linked','6ffffefc.both','7ffffffd.mapped','ppc','amd64']:argv=['--replace-needed','libchoice.so','foo.so']
    else:argv=['--replace-needed','old.so','V2']
    target=d/(n+'.out');target.write_bytes(b'sentinel')
    exit,msg=run(['Public.lean',*argv,'--output',str(target),str(d/n)])
    x=target.read_bytes()
    if argv[0]=='--force-rpath':assert x==member(p/'subjects.tar.xz',n+'/candidate') and exit==0,(n,msg)
    return n,{'argv':argv,'source':sha(srcs[n]),'exit':exit,'message':msg,'destination':sha(x),'size':len(x)}
res={'public':{},'materials':{}}
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as e:
    res['public']=dict(e.map(action,srcs))
for old,new,files in [('libchoice.so','foo.so',['one','6ffffefc.mapped','6ffffefc.linked','6ffffefc.both','7ffffffd.mapped','ppc','amd64']),('old.so','V2',['safe2.so','alias2.so','alias4.so','declared-only','wrong-count','wrong-count-unsupported','verdaux-alias'])]:
    status,out=run(['Cases.lean',old,new,*[str(d/n) for n in files]])
    assert status==0,out
    groups=re.split('(?m)^('+'|'.join(map(re.escape,files))+') ',out)
    assert groups[0]=='' and groups[1::2]==files,groups[::2]
    for n,line in zip(groups[1::2],groups[2::2]):res['materials'][n]=line.strip()
(s/(mode+'-controls.json')).write_text(json.dumps(res,indent=2,sort_keys=True))
