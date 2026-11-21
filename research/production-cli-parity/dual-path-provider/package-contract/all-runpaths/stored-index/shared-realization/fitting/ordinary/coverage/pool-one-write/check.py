"""Constrained ELF64 LE row experiment against the actual mover, cleanup and ordinary editor."""
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
TEXT = b'$ORIGIN/../lib'
HASH = lambda data: hashlib.sha256(data).hexdigest()

def unpack(b,pos,fmt):
    return struct.unpack_from('<'+fmt,b,pos)

def tables(src):
    ph,sh = unpack(src,32,'QQ')
    ps,pn,ss,sn = unpack(src,54,'HHHH')
    sections = [unpack(src,sh+i*ss,'IIQQQQIIQQ') for i in range(sn)]
    segments = [unpack(src,ph+i*ps,'IIQQQQQQ') for i in range(pn)]
    dyn, = [s for s in sections if s[1]==6]
    return ph,ps,sh,ss,sections,segments,dyn

def cases():
    lib = Path.home()/'.mamba/envs/handheld/lib'
    z = (lib/'libz.so.1.3.2').read_bytes()
    zstd = (lib/'libzstd.so.1.5.7').read_bytes()
    assert HASH(z)=='c99a8db846910b85d244c5a4188d7a45a3fb93f07cb80c9a4c646a16d7a48bf7'
    assert HASH(zstd)=='e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f'
    yield 'z',z
    yield 'zstd',zstd
    dyn = tables(z)[-1]
    rows = [unpack(z,o,'QQ') for o in range(dyn[4],dyn[4]+dyn[5],16)]
    stop = next(i for i,r in enumerate(rows) if r[0]==0)
    path = next(i for i,r in enumerate(rows) if r[0] in (15,29))
    assert rows[-1]==(0,0) and stop+2<len(rows)
    rows = rows[:path+1]+[rows[path]]+rows[path+1:-1]
    def with_rows():
        out = bytearray(z)
        for i,r in enumerate(rows):
            struct.pack_into('<QQ',out,dyn[4]+16*i,*r)
        return bytes(out)
    yield 'dup',with_rows()
    ptr = next(i for i,r in enumerate(rows) if r[0]==5)
    last = next(i for i,r in enumerate(rows) if r[0]==0)-1
    rows[ptr],rows[last] = rows[last],rows[ptr]
    yield 'dup-last',with_rows()

def fused(src):
    """One map of final bytes. Each active producer must agree with all other active producers."""
    ph,ps,sh,ss,sections,segments,dyn = tables(src)
    assignments,old_coordinates,original_copies = {},{},{}
    def assign(address,data):
        for i,x in enumerate(data,address):
            assert assignments.setdefault(i,x)==x
    def scalar(address,value):
        assign(address,struct.pack('<Q',value))
    ix = dyn[6]
    pool = sections[ix]
    rx, = [i for i,g in enumerate(segments) if g[0]==1 and g[1]&6==4]
    load = segments[rx]
    assert load[5]==load[6]
    cut = load[2]+load[5]
    pos = cut+(-(load[3]+load[5]))%max(1,pool[8])
    addr = load[3]+pos-load[2]
    idx = pool[5]
    payload = src[pool[4]:pool[4]+idx]+TEXT+b'\0'
    assert src[cut:pos+len(payload)]==bytes(pos+len(payload)-cut)
    for field in (32,40):
        scalar(ph+rx*ps+field,pos+len(payload)-load[2])
    for field,value in ((16,addr),(24,pos),(32,len(payload))):
        scalar(sh+ix*ss+field,value)
    assign(pos,payload)
    for tab in sections:
        if tab[1] in (2,11):
            for o in range(tab[4],tab[4]+tab[5],24):
                _,info,_,owner,v,_ = unpack(src,o,'IBBHQQ')
                inside = (info%16==3 and v==pool[3]) or pool[3]<=v<pool[3]+idx
                if owner==ix and pool[2]&2 and info%16!=6 and inside:
                    scalar(o+8,addr+v-pool[3])
    dynamic, = [g for g in segments if g[0]==2]
    va = dynamic[3]
    mapped, = {g[2]+va-g[3] for g in segments if g[0]==1 and g[3]<=va and va+dynamic[5]<=g[3]+g[5]}
    assert mapped == dyn[4]
    for start in (dyn[4],mapped):
        keep,off,seen = 0,start,False
        while (tag:=unpack(src,off,'Q')[0])!=0:
            value = unpack(src,off+8,'Q')[0]
            dest = start+keep*16
            if tag in (15,29):
                if seen:
                    off += 16
                    continue
                tag,value,seen = 15,idx,True
            else:
                original_copies.update(enumerate(src[off:off+16],dest))
                if tag in (5,10):
                    value = addr if tag==5 else len(payload)
                    old_coordinates.update(enumerate(struct.pack('<Q',value),off+8))
            assign(dest,struct.pack('<QQ',tag,value))
            keep += 1
            off += 16
        assert seen
        scalar(start+16*keep,0)
    shadowed = [i for i,x in old_coordinates.items() if i in assignments and assignments[i]!=x]
    stale = [i for i,x in old_coordinates.items() if i in original_copies and original_copies[i]!=x]
    residual = [i for i,x in old_coordinates.items() if i not in assignments and src[i]!=x]
    # Legacy residual choice fills only bytes outside all final active assignments.
    for i,x in old_coordinates.items():
        assignments.setdefault(i,x)
    out = bytearray(src)
    for i,x in assignments.items():
        out[i]=x
    return bytes(out), sorted(stale), sorted(shadowed), sorted(residual)

def run(sdk,lower,archive):
    native_hash='e723ae6fde2df65c01f859151ab1155215b98d8e2d99cda6cc013f151d8024ec'
    assert HASH(archive.read_bytes())=='39aebccc99514aa22751f523eab8feb615498269c8d4203ecd69eb51c022d207'
    assert HASH((lower/'Patchelf/Elf/MappedPathSet.lean').read_bytes())=='348540ee0d5001fbbcdf966d7a6593e07df17b58ba747b0f004ed4f5952cff70'
    report={}
    with tempfile.TemporaryDirectory() as td:
        d=Path(td)
        binary=d/'patchelf'
        with binary.open('wb') as f:
            subprocess.run(['zstd','-dc',archive],stdout=f,check=True)
        with binary.open('rb') as f:
            assert hashlib.file_digest(f,'sha256').hexdigest()==native_hash
        binary.chmod(0o700)
        for name,src in cases():
            file,raw,cleaned,published = [d/i for i in ('original','raw','cleaned','published')]
            file.write_bytes(src)
            env=os.environ|{'LEAN_PATH':str(lower),'PATH':str(sdk)+':'+os.environ['PATH']}
            subprocess.run([sdk/'lean','--run',HERE/'Moved.lean',file,raw,cleaned],env=env,check=True)
            built,stale,shadowed,residual = fused(src)
            assert built==raw.read_bytes()
            published.write_bytes(b'sentinel')
            normal=subprocess.run([binary,'--force-rpath','--set-rpath',TEXT,'--output',published,file],capture_output=True)
            old=b'$ORIGIN/'+(b'' if name=='zstd' else b'.')+b'\0'
            files=[src,built,cleaned.read_bytes(),published.read_bytes()]
            report[name]={'original_raw_cleaned_published':[HASH(f) for f in files],
                          'old_path_counts':[f.count(old) for f in files],'normal_exit':normal.returncode,
                          'normal_error':normal.stderr.decode().strip(),'original_row_conflicts':stale,
                          'compacted_coordinate_conflicts':shadowed,'inactive_differences':residual}
    print(json.dumps(report,indent=2))

if __name__=='__main__':
    run(*(Path(x).resolve() for x in sys.argv[1:]))
