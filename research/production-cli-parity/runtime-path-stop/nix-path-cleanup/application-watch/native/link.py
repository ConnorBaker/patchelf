"""Reproduce the two linked sources. Derive the pool input from its declared runtime path offset."""
import argparse, hashlib, json, struct, subprocess
from pathlib import Path

def decode(data):
    phoff=struct.unpack_from('<Q',data,32)[0]
    stride,count=struct.unpack_from('<HH',data,54)
    ph=[struct.unpack_from('<II6Q',data,phoff+i*stride) for i in range(count)]
    dyn,=[h for h in ph if h[0]==2]
    def file(va,n):
        offsets=[p[2]+va-p[3] for p in ph if p[0]==1 and p[3]<=va and va+n<=p[3]+p[5]]
        at,=offsets
        return at
    tags={}
    for i in range(dyn[2],dyn[2]+dyn[5],16):
        k,v=struct.unpack_from('<QQ',data,i)
        if k==0:break
        tags[k]=v
    return file,tags

def watch(obj):
    data=obj.read_bytes()
    get,tags=decode(data)
    text=subprocess.check_output(['nm','-D','--defined-only',obj],text=True)
    pc,=[int(s.split()[0],16) for s in text.splitlines() if s.split()[-1]=='read_hash']
    at=get(pc,12)
    adr,load,ret=struct.unpack_from('<III',data,at)
    assert adr & 0x9f00001f == 0x10000001 and (load,ret)==(0x38604820,0xd65f03c0)
    imm=(adr>>29&3)|((adr>>5&0x7ffff)<<2)
    if imm & 0x100000:imm-=0x200000
    va=pc+imm
    return dict(accessor=pc,watch_va=va,watch_file=get(va,32),width=32,code=data[at:at+12].hex(),
                path_va=tags[5]+tags[29],path_index=tags[29],pool_va=tags[5],
                img_sha256=hashlib.sha256(data).hexdigest())

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('work',type=Path);p.add_argument('old');a=p.parse_args()
    out=a.work.resolve();out.mkdir()
    run=lambda *args:subprocess.run(args,check=True,cwd=out)
    key=a.old.split('/')[3].split('-')[0];assert len(key)==32
    result={}
    for kind in ['pool','independent']:
        source=Path(__file__).resolve().parents[2]/'code-read'/'read-hash.s'
        assert hashlib.sha256(source.read_bytes()).hexdigest()=='7eeeec4eae44fbc60c26fc653ba107f5bd9e760edba969479a9c84e904a746d0'
        asm=source.read_text()
        if kind=='independent':asm+='\n.section .rodata,"a"\nreference:\n.ascii "'+key+'"\n'
        (out/'source.s').write_text(asm)
        run('as','-o','source.o','source.s')
        def link(*extra):run('ld','-s','-shared','--hash-style=gnu','-soname','$ORIGIN/new','-rpath',a.old,
                             *extra,'-Map',kind+'.map','source.o','-o',kind+'.so')
        if kind=='pool':
            link('--defsym=reference=ADDR(.dynstr)')
            data=(out/'pool.so').read_bytes()
            at,tags=decode(data)
            oldva=tags[5]+tags[29]
            assert data[at(oldva,len(a.old)):][:len(a.old)].decode()==a.old and a.old.startswith('/nix/store/')
            delta=tags[29]+len('/nix/store/')
            link('--defsym=reference=ADDR(.dynstr)+'+str(delta))
        else:link()
        result[kind]=watch(out/(kind+'.so'))
    (out/'sources.json').write_text(json.dumps(result,indent=2)+'\n')
