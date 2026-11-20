"""Change only dynamic declarations and exercise the actual static role projection."""
import argparse,ast,hashlib,json,os,struct,subprocess,tempfile
from pathlib import Path
from records import records
p=argparse.ArgumentParser()
for n in ('lake','mathlib','imports','out'):p.add_argument('--'+n,type=Path,required=True)
a=p.parse_args();out=Path(tempfile.mkdtemp(prefix='roles ',dir=a.out))
src=Path('/usr/bin/apt').read_bytes();sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(src)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
ph=struct.unpack_from('<Q',src,32)[0];stride,count=struct.unpack_from('<HH',src,54)
dyn,=[r for i in range(count) if (r:=struct.unpack_from('<IIQQQQQQ',src,ph+i*stride))[0]==2]
tags={}
for pos in range(dyn[2],dyn[2]+dyn[5],16):
    tag,val=struct.unpack_from('<QQ',src,pos)
    if not tag:break
    tags[tag]=(pos,val)
def alter(edits):
    b=bytearray(src)
    for addr,v in edits:struct.pack_into('<Q',b,addr,v)
    return bytes(b)
cases={'original':src,'swap-roles':alter([(tags[x][0]+8,tags[y][1]) for x,y in ((7,23),(8,2),(23,7),(2,8))]),
       'shared-roles':alter([(tags[x][0]+8,tags[y][1]) for x,y in ((7,23),(8,2))]),
       'main-absent':alter([(tags[t][0],0x70009000+t) for t in (7,8,9)]),
       'main-empty':alter([(tags[8][0]+8,0)]),'explicit-unsupported':alter([(tags[21][0],36)])}
env={k:v for k,v in os.environ.items() if k in ('HOME','LANG','LC_ALL','TMPDIR','PATH')};env['LEAN_PATH']=str(a.imports)
env['LEAN_PATH']=subprocess.check_output([a.lake,'env','printenv','LEAN_PATH'],cwd=a.mathlib,env=env,text=True).strip()
ans={}
for n,b in cases.items():
    f=out/n;f.write_bytes(b)
    r=subprocess.run([a.lake.with_name('lean'),'--run',Path(__file__).with_name('ReadRelocations.lean'),n],cwd=out,env=env,capture_output=True,text=True,check=True)
    if r.stdout.startswith('ERROR'):value=r.stdout.strip()
    else:value=[[[i,bytes(text).hex() if named else None] for i,named,text in role] for role in ast.literal_eval(r.stdout.replace('true','True').replace('false','False'))]
    if n=='explicit-unsupported': assert 'REL/RELR/packed' in value
    else:assert value==[[r['name'] for r in rows] for rows in records(b)]
    ans[n]=dict(source=sha(b),projection=value)
val=lambda n:ans[n]['projection']
assert val('swap-roles')==val('original')[::-1]
assert val('shared-roles')==[val('original')[1],val('original')[1]]
assert val('main-absent')==val('main-empty')==[[],val('original')[1]]
(out/'roles.json').write_text(json.dumps(ans,indent=2)+'\n');print(out/'roles.json')
