"""Compare the actual Lean version reader with dynamic-tag/LOAD/halfword controls."""
import argparse,ast,hashlib,json,os,struct,subprocess,sys,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
other=here.parent/'relocation-choice-independent'
sys.path.insert(0,str(other))
from records import dynamic,with_ordinal
p=argparse.ArgumentParser()
for arg in ('lake','mathlib','imports','out'):p.add_argument('--'+arg,type=Path,required=True)
a=p.parse_args();out=Path(tempfile.mkdtemp(prefix='eager phase ',dir=a.out.resolve()))
native=Path(subprocess.check_output([sys.executable,other/'native_control.py','--out',out],text=True).strip())
env={k:v for k,v in os.environ.items() if k in ('HOME','LANG','LC_ALL','TMPDIR','PATH')};env['LEAN_PATH']=str(a.imports)
env['LEAN_PATH']=subprocess.check_output([a.lake,'env','printenv','LEAN_PATH'],cwd=a.mathlib,env=env,text=True).strip()
def offsets(b):
    ph=struct.unpack_from('<Q',b,32)[0];stride,n=struct.unpack_from('<HH',b,54)
    dy,=[r for i in range(n) if (r:=struct.unpack_from('<IIQQQQQQ',b,ph+i*stride))[0]==2]
    result={}
    for pos in range(dy[2],dy[2]+dy[5],16):
        tag=struct.unpack_from('<Q',b,pos)[0]
        if not tag:break
        result[tag]=pos
    return result
def setnum(b,fmt,p,v):
    x=bytearray(b);struct.pack_into(fmt,x,p,v);return bytes(x)
def vals(b):
    tags,off=dynamic(b)
    def one(t):[v]=tags[t];return v
    count=tags.get(0x6ffffff9,[0])[0];ans=[]
    for addr,size,skip in [(7,8,count),(23,2,0)]:
        start=off(one(addr),one(size));values=[]
        for i in range(skip,one(size)//24):
            sym=struct.unpack_from('<I',b,start+24*i+12)[0]
            if 0x6ffffff0 in tags:
                v=struct.unpack_from('<H',b,off(one(0x6ffffff0)+sym*2,2))[0]
                values.append([sym,v&0x7fff])
        ans.append(values)
    return ans if 0x6ffffff0 in tags else 'ABSENT'
src=(native/'original').read_bytes();m=json.loads((native/'native.json').read_text());t=offsets(src);tags,off=dynamic(src)
ord=m['jump_row']['ordinal'];halfpos=off(tags[0x6ffffff0][0]+2*ord,2);half=struct.unpack_from('<H',src,halfpos)[0]
cases={n:(native/n).read_bytes() for n in ('original','relative','jump','relative-unmapped','uncounted-original','uncounted-other','uncounted-unmapped')}
cases.update({'versym-absent':setnum(cases['uncounted-unmapped'],'<Q',t[0x6ffffff0],0x7000fe01),
              'hidden-bit':setnum(src,'<H',halfpos,half^0x8000),
              'low-bit':setnum(src,'<H',halfpos,half^1),
              'count-absent':setnum(src,'<Q',t[0x6ffffff9],0x7000fe02),
              'count-too-large':setnum(src,'<Q',t[0x6ffffff9]+8,100000),
              'counted-nonrelative':setnum(src,'<I',m['relative_row']['offset']+8,1026),
              'ifunc':setnum(src,'<I',m['jump_row']['offset']+8,1032),
              'overlap':setnum(src,'<Q',t[23]+8,tags[7][0]),
              'duplicate-versym':setnum(src,'<Q',t[21],0x6ffffff0)})
bad={'uncounted-unmapped':'mapping','count-too-large':'relative prefix','counted-nonrelative':'relative prefix',
     'ifunc':'IRELATIVE','overlap':'overlapping','duplicate-versym':'ambiguous'}
for n,b in cases.items():(out/n).write_bytes(b)
r=subprocess.run([a.lake.with_name('lean'),'--run',here/'EagerVersymMain.lean',*cases],cwd=out,env=env,text=True,capture_output=True,check=True)
# repr may introduce line breaks in larger lists; each file's output is parsed independently then.
def read_one(n):
    run=subprocess.run([a.lake.with_name('lean'),'--run',here/'EagerVersymMain.lean',n],cwd=out,env=env,text=True,capture_output=True,check=True)
    return run.stdout.strip()
lines=r.stdout.splitlines()
if len(lines)!=len(cases):lines=[read_one(n) for n in cases]
results={}
for (n,b),s in zip(cases.items(),lines,strict=True):
    if n in bad:assert s.startswith('ERROR') and bad[n] in s,(n,s)
    elif s!='ABSENT':
        s=[[list(pair) for pair in role] for role in ast.literal_eval(s)]
        assert s==vals(b),(n,s,vals(b))
    else:assert vals(b)=='ABSENT'
    results[n]={'source_sha256':hashlib.sha256(b).hexdigest(),'read':s}
ref=lambda n:results[n]['read']
assert ref('relative')==ref('relative-unmapped')==ref('original')==ref('hidden-bit')
assert ref('low-bit')!=ref('original') and ref('jump')!=ref('original')
assert ref('count-absent')==ref('uncounted-original') and ref('uncounted-other')!=ref('uncounted-original')
assert ref('versym-absent')=='ABSENT'
(out/'receipt.json').write_text(json.dumps({'native':m,'reader':results},indent=2)+'\n');print(out/'receipt.json')
