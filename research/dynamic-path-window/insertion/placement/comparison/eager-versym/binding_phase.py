"""Native AArch64 controls for ignored/used addends and NONE 0/256."""
import argparse,hashlib,json,os,platform,struct,subprocess,sys,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'relocation-choice-independent'))
from records import dynamic,records
p=argparse.ArgumentParser();p.add_argument('--out',type=Path,required=True);a=p.parse_args()
assert platform.machine()=='aarch64'
w=Path(tempfile.mkdtemp(prefix='binding phase ',dir=a.out.resolve()))
(w/'provider.c').write_text('int chosen(void){return 7;} int other(void){return 13;}\n')
(w/'main.c').write_text('extern int chosen(void); static int n=1; int *volatile unused=&n; int main(void){return chosen()+n;}\n')
env={k:v for k,v in os.environ.items() if k in ('HOME','LANG','LC_ALL','TMPDIR','PATH')}
def build(*args):subprocess.run(['cc',*args],cwd=w,env=env,check=True)
build('-shared','-fPIC','provider.c','-Wl,-soname,libfixture.so','-o','libfixture.so')
build('-fPIE','-pie','-Wl,-z,lazy,-rpath,$ORIGIN','main.c','-L.','-lfixture','-o','original')
def symbols(path):
    lines=subprocess.check_output(['nm','--defined-only',path],cwd=w,text=True).splitlines()
    return {p[2]:int(p[0],16) for line in lines if len(p:=line.split())==3}
b=(w/'original').read_bytes();main,plt=records(b);t,_=dynamic(b)
assert t.get(30,[0])[0]&8==0 and t.get(0x6ffffffb,[0])[0]&1==0
dst=symbols('libfixture.so');delta=dst['other']-dst['chosen'];assert delta!=0
jump,=[r for r in plt if r['name'][1]==b'chosen'.hex()];assert jump['code']==1026
unused,=[r for r in main[:t[0x6ffffff9][0]] if r['site']==symbols('original')['unused']]
assert unused['code']==1027 and unused['ordinal']==0
ph=struct.unpack_from('<Q',b,32)[0];stride,count=struct.unpack_from('<HH',b,54)
dy,=[p for i in range(count) if (p:=struct.unpack_from('<IIQQQQQQ',b,ph+i*stride))[0]==2]
ct,=[pos for pos in range(dy[2],dy[2]+dy[5],16) if struct.unpack_from('<Q',b,pos)[0]==0x6ffffff9]
def put(src,fmt,off,v):
    r=bytearray(src);struct.pack_into(fmt,r,off,v);return bytes(r)
def run(name,src,now):
    f=w/name;f.write_bytes(src);f.chmod(0o755)
    environment=env|({'LD_BIND_NOW':'1'} if now else {})
    r=subprocess.run([f],cwd=w,env=environment,text=True,capture_output=True,timeout=10)
    return dict(name=name,sha256=hashlib.sha256(src).hexdigest(),bind_now=now,exit=r.returncode,stderr=r.stderr.replace(str(w)+'/',''))
out=[]
for mode in [False,True]:
    base=run('native',b,mode);alt=run('addend',put(b,'<q',jump['offset']+16,delta),mode)
    assert base['exit']==8 and alt['exit']==(14 if mode else 8),(base,alt)
    out.extend([base,alt])
for prefix in [True,False]:
    for kind in [0,256]:
        src=put(b,'<I',unused['offset']+8,kind)
        if not prefix:src=put(src,'<Q',ct+8,0)
        result=run(f'none-{kind}-counted-{prefix}',src,True)
        assert result['exit']==(8 if prefix or kind==0 else 127),result
        if kind==256 and not prefix:assert 'unexpected reloc type 0x00000100' in result['stderr'],result
        out.append(result)
(w/'binding.json').write_text(json.dumps({'libc':platform.libc_ver(),'machine':platform.machine(),'addend':delta,'jump_row':jump,'unused_row':unused,'count':t[0x6ffffff9][0],'results':out},indent=2)+'\n');print(w/'binding.json')
