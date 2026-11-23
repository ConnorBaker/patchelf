"""Observe a four-byte DYNAMIC alias after native AArch64 glibc initializes a GNU PIE."""
import argparse
from pathlib import Path
import platform
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from debug_permissions import GUEST

# _start, inherited from the debugger-slot executable, calls probe after ld.so.
PROGRAM = GUEST[:GUEST.index('#ifdef FIXED')] + r"""
extern const volatile unsigned int watch __attribute__((visibility("hidden")));
extern const unsigned char _DYNAMIC_BASE[] __attribute__((visibility("hidden")));
int probe(unsigned long *sp) {
    unsigned long out[2] = {watch,(unsigned long)_DYNAMIC_BASE};
    register long a asm("x0")=1, b asm("x1")=(long)out, c asm("x2")=sizeof out, n asm("x8")=64;
    asm volatile("svc 0" : "+r"(a) : "r"(b),"r"(c),"r"(n) : "memory");
    return 60+(out[0]!=0);
}
"""


def cases():
    for tag in (5,6):
        yield f'{tag}-leaves', [29,tag,16], 1, 'move'
        yield f'{tag}-enters', [29,tag,16], 0, 'move'
        yield f'{tag}-stationary', [tag,29,16], 0, 'keep'
        yield f'{tag}-disjoint', [29,tag,16,16], 2, 'keep'
    yield 'equal', [29,3,5,16], 1, 'keep'
    yield 'unequal', [29,3,5,16], 1, 'conservative'
    yield 'duplicate', [29,3,3,16], 1, 'move'
    for tag in (7,17,36):
        for operand in ('zero','nonzero'):
            effect=tag==36 or (tag==7 and operand=='nonzero')
            yield f'{tag}-{operand}', [29,tag,16], 1, 'move' if effect else 'keep'


def original(work,name,order,watch,readonly,run,sections):
    linked=work/'linked'
    offset=16*watch+12
    run(['cc','-nostdlib','-fPIE','-fno-stack-protector','-fuse-ld=bfd','-pie','-Wl,-z,norelro',
         '-Wl,--spare-dynamic-tags=10,--export-dynamic,-rpath,/old',
         f'-Wl,--defsym,watch=_DYNAMIC+{offset},--defsym,_DYNAMIC_BASE=_DYNAMIC',
         '-x','c','-','-o',linked],data=PROGRAM)
    raw=bytearray(linked.read_bytes())
    _,_,ss=sections(raw)
    owner,dyn=next((i,s) for i,s in enumerate(ss) if s[1]==6)
    va,base,size=dyn[3:6]
    records=list(struct.iter_unpack('<QQ',raw[base:base+size]))
    active=records[:next(i for i,(t,_) in enumerate(records) if t==0)]
    vals=dict(active)
    vals[3]=vals[6 if name=='unequal' else 5]
    vals[16]=0
    extra=[]
    if order[1] in (7,17,36):
        tag=order[1]
        size_tag,entry_tag,entry_size={7:(8,9,24),17:(18,19,16),36:(35,37,8)}[tag]
        vals[tag]=vals[5] if name.endswith('-nonzero') else 0
        extra=[(size_tag,0),(entry_tag,entry_size)]
    rows=[(t,vals[t]) for t in order]+[r for r in active if r[0] not in order]+extra+[(0,0x5a5a)]
    assert len(rows)*16 <= size
    raw[base:base+16*len(rows)]=b''.join(struct.pack('<QQ',*r) for r in rows)
    symbols=[]
    for s in [s for s in ss if s[1] in (2,11)]:
        strings=ss[s[6]][4]
        for p in range(s[4],s[4]+s[5],24):
            idx,=struct.unpack_from('<I',raw,p)
            if not raw.startswith(b'watch\0',strings+idx):
                continue
            assert struct.unpack_from('<Q',raw,p+8)[0]==va+offset
            raw[p+4]=raw[p+4]&0xf0|1
            struct.pack_into('<H',raw,p+6,owner)
            struct.pack_into('<Q',raw,p+16,4)
            symbols.append(s[1])
    assert 2 in symbols
    ph,=struct.unpack_from('<Q',raw,32)
    stride,count=struct.unpack_from('<HH',raw,54)
    reader,=[p for p in range(ph,ph+stride*count,stride) if struct.unpack_from('<I',raw,p)[0]==2]
    flags,=struct.unpack_from('<I',raw,reader+4)
    assert flags&2 and raw[16:18]==b'\x03\0'
    if readonly:
        struct.pack_into('<I',raw,reader+4,flags&~2)
    return raw,rows,base,va


def started(file,rows,base,va,watch,readonly):
    raw=file.read_bytes()
    assert raw[base+watch*16+12:base+watch*16+16]==bytes(4)
    assert list(struct.iter_unpack('<QQ',raw[base:base+len(rows)*16]))==rows
    proc=subprocess.run([file],capture_output=True,env={'LC_ALL':'C'})
    assert not proc.stderr and proc.returncode in (60,61), proc
    value,runtime=struct.unpack('<QQ',proc.stdout)
    bias=runtime-va
    tag,operand=rows[watch]
    selected=not any(t==tag for t,_ in rows[watch+1:])
    # These controls execute on AArch64 glibc. Its ABI uses RELA.
    adjust=tag in (3,5,6,36) or (tag==7 and operand!=0)
    expected=(bias+operand)>>32 if selected and adjust and not readonly else 0
    assert bias>0 and bias%4096==0 and value==expected and proc.returncode==60+(value!=0)
    return proc.returncode


def exercise(work, run, sections, previous=None, candidate=None):
    for readonly in (False,True):
        for name,order,watch,policy in cases():
            raw,rows,base,va=original(work,name,order,watch,readonly,run,sections)
            src=work/'input'
            src.write_bytes(raw)
            src.chmod(0o755)
            old=started(src,rows,base,va,watch,readonly)
            fresh=[r for r in rows if r[0]!=29]
            expected=bytearray(raw)
            expected[base:base+16*len(fresh)]=b''.join(struct.pack('<QQ',*r) for r in fresh)
            published=work/'published'
            published.write_bytes(expected)
            published.chmod(0o755)
            if previous:
                run([previous,'--remove-rpath','--output',published,src])
                assert published.read_bytes()==expected
            new=started(published,fresh,base,va,watch,readonly)
            assert (old!=new)==(not readonly and policy=='move')
            refused=not readonly and policy!='keep'
            if candidate:
                dest=work/'candidate'
                dest.write_bytes(b'sentinel')
                dest.chmod(0o755)
                res=run([candidate,'--remove-rpath','--output',dest,src],ok=False)
                assert bool(res.returncode)==refused and dest.read_bytes()==(b'sentinel' if refused else expected),(name,res)
                if not refused:
                    assert started(dest,fresh,base,va,watch,readonly)==new
            assert src.read_bytes()==raw
            if previous:
                print('R' if readonly else 'RW',name,old,new,('refused' if refused else 'published') if candidate else '')


def check(compact, work, run, sections):
    if platform.machine()!='aarch64' or platform.libc_ver()[0]!='glibc' or sys.byteorder!='little':
        print('DYNAMIC startup word test skipped: requires native little-endian AArch64 Linux glibc')
        return
    directory=work/'startup-words'
    directory.mkdir()
    exercise(directory,run,sections,candidate=compact)


if __name__=='__main__':
    from comparison import run, sections
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('previous',type=Path)
    parser.add_argument('--candidate',type=Path)
    args=parser.parse_args()
    assert platform.machine()=='aarch64' and platform.libc_ver()[0]=='glibc' and sys.byteorder=='little'
    with tempfile.TemporaryDirectory(prefix='dynamic-startup-') as tmp:
        exercise(Path(tmp),run,sections,args.previous.resolve(),args.candidate.resolve() if args.candidate else None)
