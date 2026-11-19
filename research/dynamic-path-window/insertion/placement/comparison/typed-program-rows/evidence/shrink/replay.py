import hashlib, json, struct, subprocess, sys
from pathlib import Path
up, middle, after, stage=map(Path, sys.argv[1:])
stage.mkdir(exist_ok=False)
sha=lambda b:hashlib.sha256(b).hexdigest()
def interpret(b):
    h=struct.unpack_from('<16sHHIQQQIHHHHHH',b)
    ps=[struct.unpack_from('<IIQQQQQQ',b,h[5]+i*h[9]) for i in range(h[10])]
    d,= [p for p in ps if p[0]==2]
    rows=[]
    for at in range(d[2],d[2]+d[5],16):
        t,v=struct.unpack_from('<QQ',b,at)
        if t==0: break
        rows.append((t,v,at+8))
    sva,=[v for t,v,_ in rows if t==5]
    offsets=set(p[2]+sva-p[3] for p in ps if p[0]==1 and p[3]<=sva<p[3]+p[5])
    pool,=offsets
    def s(v):
        i=pool+v
        return b[i:b.index(0,i)].decode()
    return dict(sha256=sha(b),size=len(b),root=d[3],extent=d[5],count=len(rows),paths=[[t,s(v)] for t,v,_ in rows if t in (15,29)],needed=[s(v) for t,v,_ in rows if t==1],raw_example=b.count(b'/example\x00')),rows
assert not Path('/example').exists()
assert sha(up.read_bytes())=='6e39385c169104ed8781844a983bc5503ecf03e8ab206b86507785e71f61c5f8'
data=middle.read_bytes(); info,rows=interpret(data); assert info['sha256']=='14ed6d1ce4c33f48ed9c0afe6dfe567b3cbb21ec07835fa9b951132ac3beb24e'
path,=[v for t,v,at in rows if t==29]; nc,=[at for t,v,at in rows if t==1]; alias=bytearray(data); struct.pack_into('<Q',alias,nc,path+1)
result={'oracle_sha256':sha(up.read_bytes()),'directory_absent':'/example','mutation':{'DT_NEEDED_value_offset':nc,'new_string_offset':path+1},'lean_roundtrip':interpret(after.read_bytes())[0],'controls':[]}
for name,b in [('original',data),('suffix_alias',bytes(alias))]:
    inp=stage/(name+'.in'); inp.write_bytes(b); entry={'source':interpret(b)[0],'case':name}
    for op in ['--shrink-rpath','--remove-rpath']:
        out=stage/(name+op+'.out')
        assert not Path('/example').exists()
        p=subprocess.run([up,op,'--output',out,inp],capture_output=True,env={'LC_ALL':'C'})
        assert not Path('/example').exists()
        assert p.returncode==0,(p.returncode,p.stderr)
        entry[op]=interpret(out.read_bytes())[0]
    assert inp.read_bytes()==b
    result['controls'].append(entry)
ordinary, alias = result['controls']
assert result['lean_roundtrip']['sha256']=='ce3e247aa6c83117e1b43f0bf13e759f70e96f758cbb87f19805e16ef2a230ac'
assert ordinary['--shrink-rpath']['sha256']=='ae2b42d1ad79d1678fda9bed2a1eaaac148678108f1e3c853b104deb044f470f'
assert ordinary['--remove-rpath']['sha256']=='4107aa710c1125164d27e86743a3580fc4de22866afad8dc9fb55b8ac0ab9449'
assert alias['--shrink-rpath']['sha256']=='8d3f3f6cbe80216b4629b3aceb5203fb0c440454ebcc68c47b6e431f9c219dee'
assert alias['--remove-rpath']['sha256']=='fbb6a85f5fab9ddf8462005cf8b66ee34803d1de971b2744b3b8566e641fb3e8'
print(json.dumps(result,indent=2))
