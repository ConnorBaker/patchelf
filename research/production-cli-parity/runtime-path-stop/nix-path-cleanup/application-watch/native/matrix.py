import argparse
from concurrent.futures import ThreadPoolExecutor
import json,os,subprocess
from pathlib import Path
from check import check,sha,store
from link import decode

p=argparse.ArgumentParser()
p.add_argument('lean',type=Path);p.add_argument('main',type=Path);p.add_argument('sources',type=Path)
p.add_argument('scanner',type=Path);p.add_argument('editor',type=Path);p.add_argument('out',type=Path)
a=p.parse_args()
for k,v in vars(a).items():setattr(a,k,v.resolve())
a.out.mkdir(exist_ok=False)
models=json.loads((a.sources/'sources.json').read_text())
rows=[]
new='$ORIGIN/new'
for kind,m in models.items():
    src=a.sources/(kind+'.so')
    b=src.read_bytes()
    # Elect the numeric dynamic index word via the PT_DYNAMIC RUNPATH occurrence.
    import struct
    base=struct.unpack_from('<Q',b,32)[0];width,count=struct.unpack_from('<HH',b,54)
    ph=[struct.unpack_from('<II6Q',b,base+i*width) for i in range(count)]
    dyn,=[x for x in ph if x[0]==2]
    idx,=[dyn[3]+i+8 for i in range(0,dyn[5],16) if struct.unpack_from('<Q',b,dyn[2]+i)[0]==29]
    full=(m['watch_va'],32); path=(m['path_va']+len('/nix/store/'),32)
    cases=[('none',[]),('accessor',[full]),('code-and-data',[(m['accessor'],12),full]),
           ('first',[ (full[0],1)]),('last31',[(full[0]+1,31)]),('index',[(idx,8)]),
           ('unmapped',[(0xfffffffffffff000,1)]),('index-and-path-hash',[(idx,8),path])]
    if kind=='independent':cases.append(('independent-and-path-hash',[full,path]))
    for tag,qs in cases:rows.append((kind,tag,src,qs))

def one(row):
    kind,tag,src,qs=row
    dest=a.out/(kind+'-'+tag+'.so')
    sentinel=b'preexisting destination\n'
    dest.write_bytes(sentinel)
    original=sha(src)
    cmd=[a.lean,'--run',a.main,src,dest,new,*[f'{v},{n}' for v,n in qs]]
    done=subprocess.run(cmd,capture_output=True,text=True)
    assert sha(src)==original
    r=dict(kind=kind,case=tag,request=new,watches=qs,src=original,rc=done.returncode,stdout=done.stdout,stderr=done.stderr)
    if done.returncode:
        assert dest.read_bytes()==sentinel
        r.update(destination_unchanged=True)
    else:
        before=check(src,a.scanner,a.editor,qs)
        after=check(dest,a.scanner,a.editor,qs)
        orig=before['native']['now'];post=after['native']['now']
        assert orig['extra']==post['extra'], (row,orig,post)
        assert post['paths']==[[29,new]] and after['printed_hex']==(new+'\n').encode().hex()
        assert before['found']==[store] and orig['index0_to31_hex']==store.split('-')[0].encode().hex()
        if tag in ('accessor','code-and-data','independent-and-path-hash'):
            assert orig['index0_to31_hex']==post['index0_to31_hex'] and after['found']==[store], (row,after)
        r.update(original=before,edited=after)
    (a.out/(kind+'-'+tag+'.json')).write_text(json.dumps(r,indent=2)+'\n')
    return r
with ThreadPoolExecutor(max_workers=3) as pool:
    got=list(pool.map(one,rows))
for r in got:
    print(r['kind'],r['case'],r['rc'],r.get('edited',{}).get('found'),r['stderr'].strip())
(a.out/'result.json').write_text(json.dumps(dict(scanner=sha(a.scanner),printer=sha(a.editor),store=store,controls=got),indent=2)+'\n')
