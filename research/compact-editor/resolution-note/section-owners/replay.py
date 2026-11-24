"""Exercise GNU note section, segment-file and live virtual readers through ordinary commands."""
from pathlib import Path
import collections
import os
import hashlib
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'shared-path-inventory/no-clobber/first-soname'))
import cache

BUILD=['--build-resolution-cache']
SET=['--set-soname','/old/search']
PROPERTY=0x6474e553
CACHE=b'.note.nixos.ldcache'


def rows(b):
    p=struct.unpack_from('<Q',b,32)[0]
    stride,n=struct.unpack_from('<HH',b,54)
    return [(at,struct.unpack_from('<II6Q',b,at)) for at in range(p,p+stride*n,stride)]


def named(b):
    ss=cache.sections(b)[2]
    off=ss[struct.unpack_from('<H',b,62)[0]][4]
    return [(b[off+s[0]:].split(b'\0',1)[0],s) for s in ss if s[1]==7]


def observe(probe,src,ranges):
    args=[str(i) for va,n in ranges for i in (va,n)]
    return subprocess.check_output([probe,src,*args],text=True).splitlines()


def put(src,out,kind):
    b=bytearray(src.read_bytes())
    ph=rows(b)
    if kind=='shadow':
        at,p=next((i,r) for i,r in ph if r[0]==4 and r[7]==4)
        note=bytearray(b[p[2]:p[2]+p[5]])
        note[-1]^=0xff
        # A valid, different build-ID on disk, with the old runtime address unmoved.
        struct.pack_into('<Q',b,at+8,len(b))
        b.extend(note)
    elif kind=='bss':
        at,p=next((i,r) for i,r in ph if r[0]==1 and r[2]==0)
        assert p[5]==p[6] and p[5]<4096
        struct.pack_into('<Q',b,at+40,p[5]+8192)
        b[4096]=113
    elif kind=='count':
        # Enroll the high byte of e_phnum in both actual symbol tables.
        ss=cache.sections(b)[2]
        for s in [r for r in ss if r[1] in (2,11)]:
            sym,=[i for i in range(s[4],s[4]+s[5],s[9]) if b.startswith(b'retained_first\0',
                  ss[s[6]][4]+struct.unpack_from('<I',b,i)[0])]
            struct.pack_into('<QQ',b,sym+8,57,1)
        pos,n=4096,254
        table=[]
        for _,raw in ph:
            r=list(raw)
            if r[0]==6:
                r[2:7]=[pos,pos,pos,n*56,n*56]
            if r[0]==1 and r[2]==0:
                r[5]=r[6]=pos+n*56
            table.append(r)
        table += [(0x60017627,0,0,0,0,0,0,0)]*(n-len(table))
        for i,r in enumerate(table): struct.pack_into('<II6Q',b,pos+i*56,*r)
        struct.pack_into('<Q',b,32,pos)
        struct.pack_into('<H',b,56,n)
    out.write_bytes(b)


def inputs(d):
    sub=d/'sub.so'
    cache.build(sub)
    prop=d/'property.so'
    code='#include <unistd.h>\nunsigned char storage[65537];\nint package_status(void){return getpid()>0 && !storage[0] && !storage[65536];}\n'
    subprocess.run(['cc','-shared','-nostartfiles','-fPIC','-mbranch-protection=standard','-Wl,-z,force-bti',
                    '-Wl,--build-id=sha1','-Wl,-rpath,/old/search','-x','c','-','-o',prop],input=code,text=True,check=True)
    note,= [p for _,p in rows(prop.read_bytes()) if p[0]==PROPERTY]
    assert any(p[0]==4 and p[2:]==note[2:] for _,p in rows(prop.read_bytes()))
    for kind,src in [('bss',prop),('shadow',prop),('count',sub)]: put(src,d/(kind+'.so'),kind)
    return [sub,prop,d/'bss.so',d/'shadow.so',d/'count.so']


def request(tool,flags,src,out):
    out.write_bytes(b'unpublished')
    r=subprocess.run([tool,*flags,'--output',out,src],capture_output=True)
    if r.returncode: assert out.read_bytes()==b'unpublished'
    return r.stderr.decode().strip() if r.returncode else ''


def readings(probe,src,ranges):
    b=src.read_bytes()
    lines=observe(probe,src,ranges)
    return ([p for _,p in rows(b) if p[0] in (4,PROPERTY)],
            [(name,r[3],r[4],b[r[4]:r[4]+r[5]]) for name,r in named(b)],lines)


def gnu_notes(probe,src):
    ps,ss,lines=readings(probe,src,[])
    result=collections.Counter()
    for r,entry in zip(ps,(l for l in lines if l.startswith('segment ')),strict=True):
        raw=bytes.fromhex(entry.split()[3])
        at=0
        align=max(4,r[7])
        while at+12<=len(raw):
            n,d,kind=struct.unpack_from('<III',raw,at)
            start=(12+n+align-1)//align*align+at
            if start+d>len(raw): break
            if raw[at+12:at+12+n]==b'GNU\0': result[r[0],kind,raw[start:start+d]]+=1
            at=start+(d+align-1)//align*align
    return (result,{k:v for k,_,_,v in ss if k!=CACHE})


def count_tail(source,cache_from_baseline,out):
    """Exhibit the arrangement on the constructed affine PHT-tail source alone."""
    b=bytearray(source.read_bytes()); cached=cache_from_baseline.read_bytes()
    old=rows(b); assert len(old)==254
    pt,=struct.unpack_from('<Q',b,32)
    slot=pt+56*len(old)
    target=slot+56
    _,s=next((k,r) for k,r in named(cached) if k==CACHE)
    record=cached[s[4]:s[4]+s[5]]
    end=target+len(record)
    owner,= [p for _,p in old if p[0]==1 and p[2]==p[3]==0]
    assert owner[5]==owner[6]==slot
    assert not any(b[slot:end])
    assert all(r[1]==8 or r[4]+r[5]<=slot or end<=r[4] for r in cache.sections(b)[2])
    assert all(p[2]+p[5]<=slot or end<=p[2] for _,p in old)
    for at,p in old:
        if p==owner: struct.pack_into('<QQ',b,at+32,end,end)
        if p[0]==6:
            assert p[2]==p[3]==pt and p[5]==p[6]==slot-pt
            struct.pack_into('<QQ',b,at+32,target-pt,target-pt)
    struct.pack_into('<II6Q',b,slot,4,4,target,target,target,len(record),len(record),4)
    b[target:end]=record
    struct.pack_into('<H',b,56,len(old)+1)
    sh,sw,ss=cache.sections(cached)
    idx,=struct.unpack_from('<H',b,62)
    nt=ss[idx]
    table=bytearray(cached[sh:sh+len(ss)*sw])
    assert tuple(s)==ss[-1]
    struct.pack_into('<QQ',table,(len(ss)-1)*sw+16,target,target)
    struct.pack_into('<Q',table,idx*sw+24,len(b))
    b.extend(cached[nt[4]:nt[4]+nt[5]])
    b.extend(bytes(-len(b)%8))
    struct.pack_into('<Q',b,40,len(b))
    struct.pack_into('<H',b,60,len(ss))
    b.extend(table)
    out.write_bytes(b)


def executable_counts(d,old,new,cpp):
    code=r"""#define _GNU_SOURCE
#include <elf.h>
#include <link.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/auxv.h>
static int visit(struct dl_phdr_info *i,size_t z,void *p) {
    if (*i->dlpi_name) return 0;
    unsigned long n=getauxval(AT_PHNUM);
    const void *ph=(const void *)getauxval(AT_PHDR);
    printf("%lu %u %d\n",n,i->dlpi_phnum,ph==(const void *)i->dlpi_phdr);
    *(int *)p=(n>strtoul(getenv("COUNT_LIMIT"),0,10));
    return 1;
}
int main(void) { int over=3; dl_iterate_phdr(visit,&over); return over; }
"""
    src=d/'check-count'
    subprocess.run(['cc','-fPIE','-pie','-Wl,-rpath,/old/search','-Wl,--build-id=sha1',
                    '-x','c','-','-o',src],input=code,text=True,check=True)
    orig=len(rows(src.read_bytes()))
    env=dict(os.environ,COUNT_LIMIT=str(orig+1))
    for label,tool in [('source',None),('old',old),('new',new),('C++',cpp)]:
        out=src if tool is None else d/('exe-'+label)
        if tool: assert not request(tool,BUILD,src,out)
        out.chmod(0o755)
        actual=subprocess.run([out],env=env,capture_output=True,text=True)
        n,dlpi,agrees=map(int,actual.stdout.split())
        assert n==dlpi==len(rows(out.read_bytes())) and agrees
        assert actual.returncode==(n>orig+1)
        if label=='old': assert n==orig+1
        if label=='new': assert n==orig+2
        print('main executable',label,'AT_PHNUM',n,'dlpi_phnum',dlpi,'exit',actual.returncode)


def check(d,old,new,cpp):
    probe=d/'observe'
    subprocess.run(['cc',HERE/'observe.c','-ldl','-o',probe],check=True)
    monitor=cache.monitor(d)
    executable_counts(d,old,new,cpp)
    for src in inputs(d):
        name=src.stem
        ranges=[(r[3],r[5]) for _,r in named(src.read_bytes())]
        if name=='count': ranges.append((57,1))
        if name=='bss': ranges.append((4096,1))
        ps,sections,original=readings(probe,src,ranges)
        assert original[-1]=='package 1'
        if name=='bss': assert original[-2]=='fixed 1000 00'
        if name=='shadow':
            p=next(r for r in ps if r[0]==4 and r[7]==4)
            assert 'segment 4 %x %s'%(p[3],src.read_bytes()[p[2]:p[2]+p[5]].hex()) not in original
        print(name,'original',original[0],[(x[0].decode(),x[1],x[2]) for x in sections])
        for label,tool in [('old',old),('new',new)]:
            cached=d/(name+label+'.so')
            error=request(tool,BUILD,src,cached)
            if error:
                assert ((label,name)==('old','shadow') and 'shadowed retained' in error or
                        (label,name)==('new','count') and 'observed storage' in error),(name,label,error)
                print(' ',label,error)
                continue
            assert (label,name) not in [('old','shadow'),('new','count')]
            cache_desc,status=cache.read_notes(monitor,cached)
            assert status==1 and cache_desc
            after,ss,live=readings(probe,cached,ranges)
            assert [s for s in ss if s[0]!=CACHE]==sections
            assert [l for l in live if l.startswith('fixed')]==[l for l in original if l.startswith('fixed')]
            repeat=d/'repeat.so'
            assert not request(tool,BUILD,cached,repeat)
            assert repeat.read_bytes()==cached.read_bytes()
            if label=='new':
                assert after[:-1]==ps
                assert [l for l in live if l.startswith('segment')][:-1]==[l for l in original if l.startswith('segment')]
                for p in ps: assert cached.read_bytes()[p[2]:p[2]+p[5]]==src.read_bytes()[p[2]:p[2]+p[5]]
            print(' ',label,live[0],'named and fixed readings preserved; identical repeat')
            if label=='old' and name=='count':
                alt=d/'255.so'
                count_tail(src,cached,alt)
                assert cache.read_notes(monitor,alt)==(cache_desc,1)
                kept,kept_sections,kept_live=readings(probe,alt,ranges)
                assert kept[:-1]==ps and kept_sections[:-1]==sections
                assert 'headers 255' in kept_live and 'fixed 39 00' in kept_live
                assert not request(new,BUILD,alt,repeat) and alt.read_bytes()==repeat.read_bytes()
                for successor in (new,cpp):
                    assert not request(successor,SET,alt,repeat)
                    assert cache.read_notes(monitor,repeat)[0]==cache_desc
                    assert gnu_notes(probe,repeat)==gnu_notes(probe,src)
                    readback=observe(probe,repeat,[(57,1)])
                    print('    source-specific PHT tail 255; after SET',readback[0],readback[-2])
            for follow,editor in [('C++',cpp),('Lean',new)]:
                if name=='count': continue
                out=d/'next.so'
                error=request(editor,SET,cached,out)
                if error:
                    assert follow=='C++' and label=='old' and 'non-contiguous SHT_NOTE' in error,(label,follow,name,error)
                    print('   ',follow,error)
                    continue
                assert cache.read_notes(monitor,out)==(cache_desc,0 if (name=='sub' and follow=='C++') else 1)
                assert subprocess.check_output([editor,'--print-soname',out])==b'/old/search\n'
                print('   ',follow,'SET published, named and runtime cache present, package',cache.read_notes(monitor,out)[1])
                assert gnu_notes(probe,out)==gnu_notes(probe,src),(name,label,follow,'GNU note after SONAME')
                if label=='new':
                    reset=d/'invalidated.so'
                    assert not request(editor,['--set-rpath','/new/search'],cached,reset)
                    assert cache.read_notes(monitor,reset)==(None,1)
                    assert gnu_notes(probe,reset)==gnu_notes(probe,src),(name,follow,'GNU note after drop')
                    again=d/'rebuilt.so'
                    assert not request(new,BUILD,reset,again)
                    desc2,status=cache.read_notes(monitor,again)
                    assert desc2!=cache_desc and b'/new/search' in desc2 and status==1
                    assert gnu_notes(probe,again)==gnu_notes(probe,src)
                    print('    ',follow,'RPATH invalidates, fresh Lean BUILD resolves new path and keeps GNU notes')
        if name=='property':
            cache_src=d/'from-cpp.so'
            assert not request(cpp,BUILD,src,cache_src)
            out=d/'lean-follow.so'
            assert not request(new,SET,cache_src,out)
            assert cache.read_notes(monitor,out)==cache.read_notes(monitor,cache_src)


if __name__=='__main__':
    ops=[Path(arg).resolve() for arg in sys.argv[1:]]
    print('SHA-256',*[hashlib.sha256(x.read_bytes()).hexdigest() for x in ops],flush=True)
    with tempfile.TemporaryDirectory() as prefix: check(Path(prefix),*ops)
