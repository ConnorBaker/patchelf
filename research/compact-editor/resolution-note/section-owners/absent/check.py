"""Read the actual package function, named section and mapped cache after each edit."""
from pathlib import Path
import hashlib
import runpy
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
prior=runpy.run_path(str(HERE.parent/'replay.py'))
rows,named,cache=(prior[k] for k in ('rows','named','cache'))
CACHE=b'.note.nixos.ldcache'
LIB='libstable.so'


def link(dst,body,*args):
    subprocess.run(['cc','-fPIC','-shared','-nostdlib','-fuse-ld=bfd','-x','c','-','-x','none',*args,'-o',dst],input=body,text=True,check=True)


def run(tool,flags,src,dest):
    dest.write_bytes(b'unpublished')
    r=subprocess.run([tool,*flags,'--output',dest,src],capture_output=True)
    if r.returncode: assert dest.read_bytes()==b'unpublished'
    return r.returncode,r.stdout,r.stderr,dest.read_bytes()


def mutate(src,dst,edit):
    b=bytearray(src.read_bytes()); edit(b); dst.write_bytes(b)


def view(probe,file,ranges=()):
    b=file.read_bytes()
    s=[s for name,s in named(b) if name==CACHE]
    out=subprocess.check_output([probe,file,*[str(i) for pair in ranges for i in pair]],text=True).splitlines()
    live=[]
    for line in out:
        if not line.startswith('segment 4 '): continue
        raw=bytes.fromhex(line.split()[-1])
        at=0
        while at+12<=len(raw):
            owner,n,kind=struct.unpack_from('<III',raw,at)
            start=at+((12+owner+3)//4)*4
            assert start+n<=len(raw)
            if kind==0x63a86cb6 and raw[at+12:at+12+owner]==b'NixOS\0': live.append(raw[start:start+n])
            at=start+(n+3)//4*4
    if s:
        row,=s
        raw=b[row[4]:row[4]+row[5]]
        n,=struct.unpack_from('<I',raw,4)
        desc=raw[20:20+n]
        assert live==[desc] and desc.endswith(b'\0\0')
    else:
        assert not live
        desc=None
    return desc,int(out[-1].split()[1]),[l for l in out if l.startswith('fixed')]


def check(d,old,new,cpp):
    first,second=d/'first',d/'other'
    for p,value in ((first,17),(second,29)):
        p.mkdir()
        link(p/LIB,f'int value(void){{return {value};}}','-Wl,--build-id=none','-Wl,-soname,'+LIB)
    body='extern int value(void); int package_status(void){return value();}'
    src,gnu=d/'source.so',d/'gnu.so'
    for f,note in ((src,'none'),(gnu,'sha1')):
        link(f,body,'-Wl,--build-id='+note,'-Wl,-rpath,'+str(first),'-L'+str(first),'-lstable')
    assert not named(src.read_bytes()) and not [p for _,p in rows(src.read_bytes()) if p[0]==4]
    probe=d/'observe'
    subprocess.run(['cc',HERE.parent/'observe.c','-ldl','-o',probe],check=True)
    assert view(probe,src)[:2]==(None,17)
    expected=lambda p: LIB.encode()+b'\0='+bytes(p/LIB)+b'\0\0'
    build=['--build-resolution-cache']
    assert b'no extensible PT_NOTE' in run(old,build,src,d/'old.so')[2]
    for label,producer in [('Lean',new),('C++',cpp)]:
        current=d/(label+'.so')
        assert run(producer,build,src,current)[0]==0
        assert view(probe,current)[:2]==(expected(first),17)
        for follow,successor in [('C++',cpp),('Lean',new)]:
            newname=d/'named.so'
            assert not run(successor,['--set-soname','new-name.so'],current,newname)[0]
            assert view(probe,newname)[:2]==(expected(first),17)
            assert subprocess.check_output([successor,'--print-soname',newname])==b'new-name.so\n'
            start=current
            for directory,value in [(second,29),(first,17)]:
                after=d/'edited.so'; rebuilt=d/'rebuilt.so'
                assert not run(successor,['--set-rpath',str(directory)],start,after)[0]
                assert view(probe,after)[:2]==(None,value)
                counts=[p[0] for _,p in rows(after.read_bytes())]
                result=run(new,build,after,rebuilt)
                if result[0]:
                    assert label=='C++' and b'unsupported cache section directory' in result[2],(label,follow,result[:3])
                    raw=after.read_bytes()
                    ix,=struct.unpack_from('<H',raw,62)
                    ns=cache.sections(raw)[2][ix]
                    assert ns[3] or ns[2]&2
                    print(label,'->',follow,'RPATH',directory.name,'package',value,'then Lean BUILD refuses, shstrtab flags/VA',ns[2],ns[3])
                    break
                assert view(probe,rebuilt)[:2]==(expected(directory),value)
                assert not run(new,build,rebuilt,d/'repeat.so')[0] and (d/'repeat.so').read_bytes()==rebuilt.read_bytes()
                print(label,'->',follow,'RPATH',directory.name,'pre-BUILD NOTE / NULL',counts.count(4),counts.count(0),'new cache and package',value)
                start=rebuilt
    variants={'compatible':gnu}
    ph,p=next((at,p) for at,p in rows(gnu.read_bytes()) if p[0]==4)
    assert p[7]==4 and p[2]==p[3]
    for name,edit in [('align',lambda b:struct.pack_into('<Q',b,ph+48,8)),
                      ('unmapped',lambda b:struct.pack_into('<Q',b,ph+16,0x40000000))]:
        f=d/(name+'.so'); mutate(gnu,f,edit); variants[name]=f
    empty=d/'empty.so'; mutate(gnu,empty,lambda b:struct.pack_into('<QQ',b,ph+32,0,0)); variants['empty']=empty
    def shadow(b):
        data=bytearray(b[p[2]:p[2]+p[5]]); data[-1]^=0x55
        struct.pack_into('<Q',b,ph+8,len(b)); b.extend(data)
    f=d/'shadow.so'; mutate(gnu,f,shadow); variants['shadow']=f
    cached=d/'owned.so'; assert not run(new,build,src,cached)[0]
    pt,_=next((at,p) for at,p in rows(cached.read_bytes()) if p[0]==4)
    sh,sw,ss=cache.sections(cached.read_bytes())
    row,=[s for k,s in named(cached.read_bytes()) if k==CACHE]
    st=sh+ss.index(row)*sw
    for name,edit in [('named-only',lambda b:struct.pack_into('<I',b,pt,0x60012345)),
                      ('runtime-only',lambda b:struct.pack_into('<I',b,st,0))]:
        f=d/(name+'.so'); mutate(cached,f,edit); variants[name]=f
    for name,f in variants.items():
        for flags in [build,['--debug',*build]]:
            out=d/'comparison.so'
            a=run(old,flags,f,out); b=run(new,flags,f,out)
            assert a==b and a[0]==(name not in ('compatible','empty')),(name,flags,a[:3],b[:3])
        print(name,'same file action, stderr, stdout',a[0])
    orphan=d/'independent.so'
    mutate(gnu,orphan,lambda b:struct.pack_into('<I',b,ph,0x60012345))
    before=named(orphan.read_bytes())
    o=d/'independent-cache.so'; assert not run(new,build,orphan,o)[0]
    assert before==[(k,s) for k,s in named(o.read_bytes()) if k!=CACHE]
    for _,r in before:
        va,pos,n=r[3:6]
        assert orphan.read_bytes()[pos:pos+n]==o.read_bytes()[pos:pos+n]
        assert view(probe,orphan,[(va,n)])[2]==view(probe,o,[(va,n)])[2]
    assert view(probe,o)[:2]==(expected(first),17)
    print('orphan GNU named section, original physical and virtual bytes retained; new descriptor and package 17')


if __name__=='__main__':
    tools=[Path(x).resolve() for x in sys.argv[1:]]
    print('SHA-256',*[hashlib.sha256(t.read_bytes()).hexdigest() for t in tools])
    with tempfile.TemporaryDirectory() as td: check(Path(td),*tools)
