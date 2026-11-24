"""One fixed-directory realization and subscribers to its changed declarations."""
import argparse, json, os, shutil, struct, subprocess, tempfile
from pathlib import Path
from replay import ELF, SOURCE, REPO, INTERP, RUNPATH, digest, translate, binutils

PAGES=(4096,8192,16384,32768,65536)

def terminal(e):
    loads=[(i,p) for i,p in enumerate(e.ps) if p[0]==1]
    idx,first=loads[0]
    assert first[1:3]==(5,0) and first[5]==first[6] and e.named['.dynstr'][8]==1
    raw=INTERP.encode()+b'\0'
    pool=e.body('.dynstr')+RUNPATH.encode()+b'\0'
    b=bytearray(e.b+raw+pool)
    # Keep the enlarged RX page range disjoint from the following LOADs in every source world.
    for page in PAGES:
        if any((first[3]+len(b)+page-1)//page>p[3]//page for _,p in loads[1:]): return None
    def put(fmt,pos,*items):
        struct.pack_into(e.order+fmt,b,pos,*items)
    at=len(e.b)
    base=first[3]
    ptr=e.ph+idx*e.pe
    put(e.word*2,ptr+(16 if e.width==4 else 32),len(b),len(b))
    for n,pos,sz in [('.interp',at,len(raw)),('.dynstr',at+len(raw),len(pool))]:
        sec=e.ss.index(e.named[n])
        put(3*e.word,e.sh+sec*e.se+(12 if e.width==4 else 16),base+pos,pos,sz)
    i,interp=next((i,p) for i,p in enumerate(e.ps) if p[0]==3)
    assert interp[4]==interp[3] and first[4]==base
    put(5*e.word,e.ph+i*e.pe+(4 if e.width==4 else 8),at,base+at,base+at,len(raw),len(raw))
    rows=e.rows(e.body('.dynamic'))
    dyn=e.named['.dynamic']
    assert not any(t in (15,29) for t,v in rows) and (len(rows)+2)*2*e.width<=dyn[5]
    for i,(tag,value) in enumerate(rows):
        if tag in (5,10): put(e.word,dyn[4]+(2*i+1)*e.width,base+at+len(raw) if tag==5 else len(pool))
    put(4*e.word,dyn[4]+len(rows)*2*e.width,29,len(e.body('.dynstr')),0,0)
    return bytes(b)

def subscribers(src,vas):
    """Two ELF object declarations and a main-image entry writing their two bytes to stdout."""
    e=ELF(src)
    b=bytearray(src)
    sym=e.named['.symtab']
    names=e.body('.strtab')
    entries={names[k:names.index(0,k)]:i for i in range(sym[4],sym[4]+sym[5],sym[9]) for (k,) in [e.read('I',i)]}
    words=[0x9421fff0]  # Allocate a 16-byte stack frame.
    for i,(name,va) in enumerate(zip([b'__CTOR_LIST__',b'__FRAME_END__'],vas,strict=True)):
        pos=entries[name]
        assert e.read('I',pos+8)==(0,) and b[pos+12]&15==1
        struct.pack_into('>II',b,pos+4,va,1)
        struct.pack_into('>H',b,pos+14,0xfff1)
        words.extend([0x3c800000+((va+32768)>>16),0x88640000+(va&65535),0x98610008+i])
    # write(1, sp+8, 2); exit(0).
    words.extend([0x38600001,0x38810008,0x38a00002,0x38000004,0x44000002,0x38600000,0x38000001,0x44000002])
    ep=e.read('I',24)[0]
    off,=[p[2]+ep-p[3] for p in e.ps if p[0]==1 and p[3]<=ep<p[3]+p[5]]
    struct.pack_into('>'+len(words)*'I',b,off,*words)
    return bytes(b)

def source(name):
    return subprocess.check_output(['git','-C',REPO,'show',SOURCE+':tests/no-rpath-prebuild/no-rpath-'+name])

def verify(old):
    data=terminal(old)
    if not data: return 'extended LOAD could overlap a later LOAD page'
    out=ELF(data)
    a,b=old.inspect(),out.inspect()
    assert out.ph==old.ph and out.sh==old.sh and len(out.ps)==len(old.ps)
    assert next(p for p in old.ps if p[0]==6)==next(p for p in out.ps if p[0]==6)
    assert old.b[:old.eh]==out.b[:out.eh]
    orig,rows=(e.rows(e.body('.dynamic')) for e in (old,out))
    assert all(x==y or x[0]==y[0] in (5,10) for x,y in zip(orig,rows[:-1],strict=True))
    assert rows[-1]==(29,len(old.body('.dynstr'))) and out.body('.dynstr')==old.body('.dynstr')+RUNPATH.encode()+b'\0'
    assert b['needed']==a['needed'] and b['symbols']==a['symbols'] and b['paths']==[RUNPATH]
    assert out.body('.interp')==INTERP.encode()+b'\0' and binutils(old.b)==binutils(out.b)
    assert all(out.named[k]==s and (s[1]==8 or out.body(k)==old.body(k)) for k,s in old.named.items()
               if k not in ('.interp','.dynamic','.dynstr'))
    return [len(old.b),len(data),digest(data)]

def sources():
    original=source('powerpc')
    e=ELF(original)
    idx,ph=next((j,p) for j,p in enumerate(e.ps) if p[0]==6)
    load=next(j for j,p in enumerate(e.ps) if p[0]==1)
    slot=next(j for j,(t,_) in enumerate(e.rows(e.body('.dynamic'))) if t==21)
    debugger=e.named['.dynamic'][3]+slot*8+4
    hdr=ph[3]+idx*e.pe+5
    size=ph[3]+load*e.pe+16
    return {'official':original, 'phdr-debug':subscribers(original,[hdr,debugger]),
            'load-size-debug':subscribers(original,[size+3,debugger]),
            'load-size-neighbor-debug':subscribers(original,[size+4,debugger])}

def run(a):
    exe=Path(a.editor).resolve() if a.editor else None
    if exe: assert digest(exe.read_bytes())=='dbff2f6f98339a003ee1601eac122517752d5d7765801494e609d4ebc9fbc03a'
    assert digest(Path(a.ld).read_bytes())=='c2746c24ee642a62ae885782890669c7323e3c2000a9d26d4e223dfaee44e7de'
    assert digest(Path(a.libc).read_bytes())=='c0e1db47addb1f3981160672384d4f4f0f18a9d3c8a37db0fe06682288b4742d'
    qemu=Path(a.qemu).resolve()
    assert digest(qemu.read_bytes())=='27332630306a915dbc536882987274a3ccfd301aa6f798c1c74c58ae41a28e64'
    report={n:verify(ELF(source(n))) for n in 'alpha ia64 mips mipsel pie-powerpc powerpc sh4 sparc'.split()}
    traces={}
    with tempfile.TemporaryDirectory() as temp:
        d=Path(temp)
        for name in ['lib','foo']: (d/name).mkdir()
        shutil.copyfile(a.ld,d/'lib/ld.so.1')
        (d/'lib/ld.so.1').chmod(0o755)
        (d/INTERP[1:]).symlink_to('ld.so.1')
        shutil.copyfile(a.libc,d/'foo/libc.so.6')
        def call(*cmd):
            p=subprocess.run(cmd,cwd=d,capture_output=True,env={'LC_ALL':'C','PATH':os.defpath},timeout=20)
            return p.returncode,p.stdout,p.stderr
        for n,src in sources().items():
            times={}
            for k,b in [('original',src),('prefix',translate(ELF(src))),('eof',terminal(ELF(src)))]:
                f=d/'input'
                f.write_bytes(b)
                f.chmod(0o755)
                env=['-E','LD_LIBRARY_PATH=/foo'] if k=='original' else []
                ys=[]
                for binding in ([],['-E','LD_BIND_NOW=1']):
                    rc,stdout,stderr=call(qemu,'-L',d,*env,*binding,f)
                    assert rc==0 and not stderr,(n,k,rc,stderr)
                    ys.append(stdout.hex())
                if k=='eof':
                    (d/'foo/libc.so.6').rename(d/'provider')
                    rc,_,err=call(qemu,'-L',d,f)
                    assert rc==127 and b'libc.so.6' in err
                    (d/'provider').rename(d/'foo/libc.so.6')
                    if exe:
                        for flag,expected in [('--print-interpreter',INTERP),('--print-rpath',RUNPATH),('--print-needed','libc.so.6')]:
                            assert call(exe,flag,f)==(0,(expected+'\n').encode(),b'')
                        assert call(exe,'--build-resolution-cache',f)==(1,b'',b'patchelf: uninspected resolution-note memory readers\n')
                        assert f.read_bytes()==b
                times[k]=dict(sha256=digest(b),stdout_hex=ys)
            traces[n]=times
            def values(k): return times[k]['stdout_hex']
            if n=='load-size-debug':
                assert values('eof')!=values('original') and values('prefix')==values('original')
            else: assert values('eof')==values('original')
            if n=='phdr-debug': assert values('prefix')!=values('original')
        if exe:
            f=d/'source'
            f.write_bytes(source('powerpc'))
            fresh=d/'out'
            fresh.write_bytes(b'prior')
            rc,stdout,err=call(exe,'--page-size','4096','--set-interpreter',INTERP,'--set-rpath',RUNPATH,'--output',fresh,f)
            assert rc==1 and not stdout and fresh.read_bytes()==b'prior'
            printed=call(exe,'--page-size','4096','--print-interpreter','--print-rpath','--set-interpreter',INTERP,
                         '--set-rpath',RUNPATH,'--output',fresh,f)
            assert printed==(rc,b'/lib/ld.so.1\n',err) and fresh.read_bytes()==b'prior'
            report['public_set']=err.decode().strip()
    report['guests']=traces
    return report

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ('qemu','ld','libc'): parser.add_argument('--'+arg,required=True)
    parser.add_argument('--editor')
    print(json.dumps(run(parser.parse_args()),indent=2))
