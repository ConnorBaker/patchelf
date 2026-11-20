"""Check the five admitted source/request pairs and two source admission challengers."""
import argparse, ast, hashlib, json, os, struct, subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
parser=argparse.ArgumentParser(description=__doc__)
for key in ('source','imports','lake','mathlib','out'):
    parser.add_argument('--'+key,type=Path,required=True)
a={k:v.resolve() for k,v in vars(parser.parse_args()).items()}
here=Path(__file__).resolve().parent
a['out'].mkdir(parents=True,exist_ok=False)
env={k:v for k,v in os.environ.items() if k in ('PATH','HOME','LANG','LC_ALL','ELAN_HOME','TMPDIR')}
env['LEAN_PATH']=str(a['imports'])
def run(cli,*args,ok=True):
    r=subprocess.run([a['lake'],'env','lean','--run',cli,*args],cwd=a['mathlib'],env=env,capture_output=True,text=True,timeout=180)
    assert (r.returncode==0)==ok and 'warning:' not in r.stdout+r.stderr,r
    return (r.stdout if ok else r.stderr).strip()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def view(p):
    v=run(here.parent/'runtime-symbol-runpath-choice/SymbolRunpathMain.lean','read',p)
    return ast.literal_eval(v.replace('true','True').replace('false','False'))
apt=here.parent/'runtime-newtext/fixtures/apt.elf'
assert sha(apt)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
src=a['source'];assert sha(src)=='a471922cf522134cbaa8d9d9140889bf4194e93cf02df5d65d99e1145fbb3635'
data=bytearray(src.read_bytes())
ph,sh=struct.unpack_from('<2Q',data,32)
pn,_,sn=struct.unpack_from('<3H',data,56)
def u32(off):return struct.unpack_from('<I',data,off)[0]
def u64(off):return struct.unpack_from('<Q',data,off)[0]
pd,=[ph+i*56 for i in range(pn) if u32(ph+i*56)==2]
sd,=[sh+i*64 for i in range(sn) if u32(sh+i*64+4)==6]
end=u64(pd+8)+u64(pd+32)
watch,=[sh+i*64 for i in range(sn) if u32(sh+i*64+4)==1 and u64(sh+i*64+24)==end]
for off in (pd+32,pd+40,sd+32):
    assert u64(off)==416
    struct.pack_into('<Q',data,off,432)
no_watch=a['out']/'capacity-only.elf';no_watch.write_bytes(data)
va,offset,size=struct.unpack_from('<3Q',data,watch+16)
struct.pack_into('<3Q',data,watch+16,va+16,offset+16,size-16)
wider=a['out']/'capacity-and-watch.elf';wider.write_bytes(data)
assert sha(wider)=='5d7becc8a81d4b16f7c150ff18b03133e917433ea737437c2fd108684293fba2'
cases=[(apt,'libc.so.6','stored','1b8bd6dd','8131e32f'),(apt,'$ORIGIN/lib','fresh','a08d891d','c8907c4c'),
       (src,'xxxxxxxx','rehome','e59f6384','da76c111'),(src,'shared','rehome','92e89542','e4feaf59'),
       (wider,'shared','rehome','e653b683','59f39e97')]
cli=here/'sources/ThreePolicyCompositionMain.lean'
def test(job):
    i,(f,t,policy,mid,rem)=job;before=sha(f)
    m=a['out']/f'{i}.set';d=a['out']/f'{i}.removed'
    how=run(cli,f,t,m,d).splitlines()
    assert how[0].endswith(policy) and sha(m).startswith(mid) and sha(d).startswith(rem)
    ordinary_m=a['out']/f'{i}.ordinary-set';ordinary_d=a['out']/f'{i}.ordinary-removed'
    run(here/'sources/RunThenRemoveMain.lean',f,t,ordinary_m,ordinary_d)
    assert ordinary_m.read_bytes()==m.read_bytes() and ordinary_d.read_bytes()==d.read_bytes()
    old,change,final=map(view,(f,m,d))
    assert change==([(29,list(t.encode()))],old[1],old[2])
    assert old[0]==[] and final==old and sha(f)==before
    return dict(source=before,text=t,policy=how[0],removal=how[1],middle=sha(m),end=sha(d),
                source_qualified=True,ordinary_equal=True,names=len(old[2]),restored=True)
with ThreadPoolExecutor(max_workers=2) as workers: rows=list(workers.map(test,enumerate(cases)))
alias=a['out']/'symbol-overlap.elf';data=bytearray(apt.read_bytes());struct.pack_into('<I',data,768,1691);alias.write_bytes(data)
assert view(alias)[2][3]==(True,[])
errors=[]
for f,t in [(no_watch,'shared'),(alias,'$ORIGIN/lib')]:
    m=a['out']/(f.name+'.sentinel');d=a['out']/(f.name+'.unused');m.write_bytes(b'keep')
    err=run(cli,f,t,m,d,ok=False);assert not d.exists() and m.read_bytes()==b'keep'
    errors.append(dict(source=sha(f),text=t,error=err))
print(json.dumps(dict(cases=rows,refusals=errors),indent=2))
