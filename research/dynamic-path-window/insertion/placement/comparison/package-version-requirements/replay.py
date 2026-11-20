"""Test the independently elected Need reader and ordinary branch footprints on pinned apt."""
import argparse, ast, hashlib, json, os, struct, subprocess, tempfile
from pathlib import Path

def reference(data):
    shoff, = struct.unpack_from("<Q",data,40)
    stride,count = struct.unpack_from("<HH",data,58)
    sh = [struct.unpack_from("<IIQQQQIIQQ",data,shoff+i*stride) for i in range(count)]
    tables = [(i,t) for i,t in enumerate(sh) if t[1]==0x6ffffffe]
    (number,table), = tables
    pool = sh[table[6]]
    def text(i):
        begin=pool[4]+i
        return list(data[begin:data.index(b'\0',begin)])
    rows,fields=[],{}
    pos=table[4]
    while True:
        rev,cnt,provider,aux,nxt = struct.unpack_from("<HHIII",data,pos)
        children=[]
        if bytes(text(provider))==b'libc.so.6':
            fields['provider']=pos+4
        at=pos+aux
        for i in range(cnt):
            h,flags,idx,name,step=struct.unpack_from("<IHHII",data,at)
            children.append((text(name),h,flags,idx))
            if idx==7:
                fields['aux']=at+8
            assert bool(step)==(i+1<cnt)
            at+=step
        rows.append((text(provider),rev,children))
        if not nxt: break
        pos+=nxt
    assert len(rows)==table[7] and sum(len(x[2]) for x in rows)==11
    return rows,fields,pool[4],shoff+number*stride+40

def variant(data,key,end):
    _,fields,pool,_=reference(data)
    ptr=fields[key]
    name,=struct.unpack_from('<I',data,ptr)
    start=pool+name
    text=data[start:data.index(b'\0',start)]
    copy=end-len(text)
    assert copy>=pool and data[copy:3719]==bytes(3719-copy)
    out=bytearray(data)
    out[copy:end]=text
    struct.pack_into('<I',out,ptr,copy-pool)
    return bytes(out)

def split(data):
    rows,fields,pool,linkpos=reference(data)
    shoff,=struct.unpack_from('<Q',data,40)
    stride,=struct.unpack_from('<H',data,58)
    r=bytearray(data)
    copy=len(r)
    r.extend(r[pool:pool+1703])
    sec=shoff+26*stride
    assert struct.unpack_from('<I',r,sec+4)==(1,)
    struct.pack_into('<I',r,sec+4,3)
    struct.pack_into('<QQ',r,sec+24,copy,1703)
    struct.pack_into('<I',r,linkpos,26)
    return bytes(r)

def sha(data): return hashlib.sha256(data).hexdigest()

def run():
    a=argparse.ArgumentParser()
    for key in ['lake','mathlib','imports','source','eager','out']:
        a.add_argument('--'+key,required=True,type=Path)
    x=a.parse_args()
    x.out.mkdir(parents=True,exist_ok=True)
    root=Path(tempfile.mkdtemp(prefix='actual GNU requirements ',dir=x.out))
    env={k:os.environ[k] for k in ['HOME','PATH','LANG','LC_ALL','TMPDIR'] if k in os.environ}
    env['LEAN_PATH']=str(x.imports.resolve())
    def lean(source,*args,success=True):
        c=subprocess.run([x.lake.resolve(),'env','lean','--run',source.resolve(),*args],env=env,cwd=x.mathlib,text=True,capture_output=True)
        if success: assert c.returncode==0,(c.stderr,c.stdout)
        return c
    def read(file):
        return ast.literal_eval(lean(x.source,'read',file).stdout.strip())
    def check(file):
        o=lean(x.source,'check',file).stdout.replace('true','True').replace('false','False')
        stored,rt,sh=ast.literal_eval(o)
        return stored,(rt,sh)
    data=Path('/usr/bin/apt').read_bytes()
    assert sha(data)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
    baseline=reference(data)[0]
    cases=[('apt',data,True)]
    cases += [(f'{key}-{end}',variant(data,key,end),end==3706) for key in ['provider','aux'] for end in [3707,3706]]
    results={}
    for name,content,clear in cases:
        source=root/name
        source.write_bytes(content)
        old=read(source)
        checked=check(source)
        assert old==(baseline,baseline) and checked==((True,True),(clear,clear))
        record={'source':sha(content),'stored_and_fresh':checked,'targets':{}}
        for branch,text in [('stored','libc.so.6'),('fresh','$ORIGIN/lib')]:
            target=root/(name+' '+branch)
            tag=lean(x.eager,'eager',source,target,text).stdout.strip()
            assert tag.endswith('.'+branch)
            new=read(target)
            real=reference(target.read_bytes())[0]
            intact=branch=='stored' or clear
            assert new==(real,real) and (old==new)==intact
            assert source.read_bytes()==content
            record['targets'][branch]={'sha256':sha(target.read_bytes()),'ordered_requirements_preserved':intact}
        results[name]=record
    source=root/'independent linked STRTAB'
    source.write_bytes(split(variant(data,'aux',3707)))
    old=read(source)
    checked=check(source)
    assert old==(baseline,baseline) and checked==((True,True),(False,True))
    target=root/'split target'
    assert lean(x.eager,'eager',source,target,'$ORIGIN/lib').stdout.strip().endswith('.fresh')
    rt,linked=read(target)
    assert rt!=baseline and linked==baseline==reference(target.read_bytes())[0]
    results['split-linked-pool']={'source':sha(source.read_bytes()),'fresh':sha(target.read_bytes()),
        'stored_and_fresh':checked,'source_both_match':True,'target_runtime_matches':False,'target_linked_matches':True}
    print(json.dumps({'providers':len(baseline),'auxiliaries':sum(len(x[2]) for x in baseline),'cases':results},indent=2))
if __name__=='__main__': run()
