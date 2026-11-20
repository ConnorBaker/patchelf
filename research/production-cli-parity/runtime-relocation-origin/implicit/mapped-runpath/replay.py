"""Execute both providers and the independent nominal/shadow pair with a selected writer."""
from pathlib import Path
import hashlib,json,struct,subprocess,argparse,os
p=argparse.ArgumentParser()
for opt in ['writer','cpp','qemu','guest','fixtures','out']:
    p.add_argument('--'+opt,type=lambda s:Path(s).resolve(),required=True)
p.add_argument('--expect',choices=('defect','repair'),required=True)
a=p.parse_args()
a.out.mkdir(exist_ok=False)
def invoke(argv):
    env={k:v for k,v in os.environ.items() if k not in ('LD_LIBRARY_PATH','LD_PRELOAD','LD_AUDIT','LD_DEBUG')}
    return subprocess.run(argv,env=env,capture_output=True,check=False,timeout=15)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def observe(path):
    b=path.read_bytes()
    # This fixture separately identifies these two file origins in generate.py.
    linked=b[4117:4127].split(b'\0')[0].decode()
    mapped=b[(20501 if len(b)>20480 else 4117):][:10].split(b'\0')[0].decode()
    return dict(sha=sha(path),section=linked,page=mapped,
                query=invoke([a.writer,'--print-rpath',path]).stdout.decode().strip(),
                upstream_query=invoke([a.cpp,'--print-rpath',path]).stdout.decode().strip(),
                provider=invoke([a.qemu,'-L',a.guest,path]).returncode)
for sub in ['a','b']:
    (a.out/sub).symlink_to(a.fixtures/sub,target_is_directory=True)
records={}
for name in ['source','shadow']:
    src=a.fixtures/name
    original=observe(src)
    assert original['provider']==35 and original['page']=='$ORIGIN/a'
    dst=a.out/name
    r=invoke([a.writer,'--set-rpath','$ORIGIN/b','--output',dst,src])
    assert r.returncode==0,(name,r.stderr)
    dst.chmod(0o755)
    out=observe(dst)
    assert sha(src)==original['sha'] and out['section']==out['query']==out['upstream_query']=='$ORIGIN/b'
    defect=(name=='shadow' and a.expect=='defect')
    assert out['provider']==(35 if defect else 88) and out['page']==('$ORIGIN/a' if defect else '$ORIGIN/b'),out
    records[name]={'original':original,'emitted':out}
if a.expect=='defect':
    old=a.out/'shadow';data=bytearray(old.read_bytes());assert data[20509]==97 and data[4125]==98
    for name,pos,val,code,section in [('both',20509,98,88,'b'),('mapped-only',4125,97,88,'a')]:
        data[pos]=val
        dst=a.out/name;dst.write_bytes(data);dst.chmod(0o755)
        out=observe(dst);assert out['query']==out['upstream_query']=='$ORIGIN/'+section and out['provider']==code
        records[name]=out
print(json.dumps({'writer':sha(a.writer),'cpp':sha(a.cpp),'qemu':sha(a.qemu),'loader':sha(a.guest/'lib/ld-linux.so.2'),'cases':records},indent=2))
