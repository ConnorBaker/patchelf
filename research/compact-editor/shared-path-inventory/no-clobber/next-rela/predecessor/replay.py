"""Matched original, bare, printed, repeated, declared and private GNU DSO observations."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,os,re,runpy,shutil,struct,subprocess,sys
sys.dont_write_bytecode=True
from place import place
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[5]
M=runpy.run_path(str(ROOT/'research/compact-editor/shared-path-inventory/replay.py'))
TOOL=HERE/'cmd.py'
SELECTED=Path(sys.argv[1]).resolve()
LONG=M['LONG']
def cmd(*args,cwd=None):
    return subprocess.check_output(args,cwd=cwd)
def info(data):
    ss=M['sections'](data)[2]
    base=ss[struct.unpack_from('<H',data,62)[0]][4]
    return {data[base+s[0]:data.index(0,base+s[0])].decode():(i,s) for i,s in enumerate(ss)}
def bytes_at(b,s): return b[s[4]:s[4]+s[5]]
def coords(b):
    return tuple((n,hex(q[4]),q[5]) for n,(_,q) in info(b).items() if n in ('.dynsym','.dynstr','.rela.dyn','.rela.plt'))
def digest(b): return hashlib.sha256(b).hexdigest()
def check_geometry(old,new):
    src,dst=info(old),info(new)
    dynbytes=bytes_at(new,dst['.dynamic'][1])
    tags={}
    for tag,val in struct.iter_unpack('<QQ',dynbytes):
        if tag==0: break
        tags[tag]=val
    for tag,section in [(5,'.dynstr'),(6,'.dynsym'),(7,'.rela.dyn'),(23,'.rela.plt'),
                        (4,'.hash'),(0x6ffffef5,'.gnu.hash'),(0x6ffffff0,'.gnu.version'),
                        (0x6ffffffc,'.gnu.version_d'),(0x6ffffffe,'.gnu.version_r')]:
        if section in dst: assert tags[tag]==dst[section][1][3]
    assert tags[10]==dst['.dynstr'][1][5] and tags[8]==dst['.rela.dyn'][1][5] and tags[2]==dst['.rela.plt'][1][5]
    for n in ['.rela.dyn','.rela.plt','.gnu.hash','.hash','.gnu.version']:
        if n in src:
            _,a=src[n];_,b=dst[n]
            assert a==b and bytes_at(old,a)==bytes_at(new,b)
    used=sorted((s[4],s[4]+s[5],n) for n,(_,s) in dst.items() if s[1]!=8 and s[5])
    assert all(x[1]<=y[0] for x,y in zip(used,used[1:]))
    pool=dst['.dynstr'][1]
    assert new[pool[4]]==new[pool[4]+pool[5]-1]==0
    for n,(_,s) in src.items():
        if n.startswith('.debug') or n in ['.strtab','.shstrtab','.comment']:
            assert bytes_at(old,s)==bytes_at(new,dst[n][1])
def stock(d):
    (d/'src').mkdir();(d/'tests').mkdir()
    (d/'src/patchelf').symlink_to(TOOL)
    shutil.copyfile(ROOT/'tests/shared-rpath.c',d/'shared-rpath.c')
    cmd('gcc',f'-fdebug-prefix-map={d}=/tmp/patchelf-final-options.YWDr6j6L/src/tests',
        '-fpic','-g','-O2','-c','shared-rpath.c','-o','shared-rpath.o',cwd=d)
    f=d/'tests/libshared-rpath.so'
    cmd('gcc','-fpic','-g','-O2','-Wl,--disable-new-dtags','-shared','-L.','-Wl,-rpath=a_symbol_name','-o',f,'shared-rpath.o',cwd=d)
    orig=f.read_bytes()
    assert digest(orig)=='bfb2742116f67b71ee1ecbbcd1af9902220736dc4584e39096ed37125a330e13'
    assert digest(SELECTED.read_bytes())=='7191196aa27d03d6558fcc61a92210c07d164ac556e6dd1fb9421fe26c1d33f1'
    (d/'src/patchelf').unlink();(d/'src/patchelf').symlink_to(SELECTED)
    selected=subprocess.run(['sh','-e',ROOT/'tests/shared-rpath.sh'],cwd=d/'tests',capture_output=True)
    assert selected.returncode==1 and selected.stderr==b''
    print('selected official script failed, SHA-256',digest(SELECTED.read_bytes()))
    (d/'src/patchelf').unlink();(d/'src/patchelf').symlink_to(TOOL)
    cmd('sh','-e',ROOT/'tests/shared-rpath.sh',cwd=d/'tests')
    print('official unmodified script PASS, original',digest(orig),coords(orig))
    from forward import beyond
    locations=lambda b:[x.start() for x in re.finditer(b'a_symbol_name\0',b)]
    assert locations(orig)==[0x349,0x1017d,0x10a31]
    (d/'stock-align.ld').write_text('SECTIONS { . = ALIGN(512); } INSERT BEFORE .init;')
    padded=d/'stock-aligned.so';first=d/'aligned-long.so';again=d/'aligned-longer.so'
    cmd('gcc','-fpic','-g','-O2','-Wl,-T,stock-align.ld,--disable-new-dtags','-shared','-L.','-Wl,-rpath=a_symbol_name','-o',padded,'shared-rpath.o',cwd=d)
    pad=padded.read_bytes();s=info(pad)
    assert s['.init'][1][4]-(s['.rela.plt'][1][4]+s['.rela.plt'][1][5])==440
    first.write_bytes(beyond(pad,LONG.encode()))
    cmd(SELECTED,'--set-rpath',LONG+'__even_larger','--output',again,first)
    for f0,n in [(first,0),(again,1)]:
        lines=cmd('strings',f0).splitlines()
        assert sum(b'a_symbol_name' in l for l in lines)==3 and sum(b'XXXXXXXX' in l for l in lines)==n
        assert cmd('nm','-D',padded)==cmd('nm','-D',f0)
    print('aligned stock, 440 bytes, first plus repeated ordinary command: 3/0 then 3/1')
    def read(src,out,value,expected):
        result=cmd('lake','env','lean','--run',HERE/'Read.lean',src,out,value,cwd=SELECTED.parents[3])
        assert b'all role readings agree true' in result and b'old file reading true' in result
        assert ('at original index in active pool '+expected).encode() in result
        print('selected Lean readback',out.name,result.decode().strip().replace('\n',', '))
    read(padded,first,LONG,'true');read(first,again,LONG+'__even_larger','true')
    for target,base,value,prev in [('long',f,LONG,'a_symbol_name'),('short',f,'shrt_rpth','a_symbol_name'),
                                    ('longer',d/'long',LONG+'__even_larger',LONG)]:
        out=d/target;second=d/'printed'
        assert cmd(TOOL,'--set-rpath',value,'--output',out,base)==b''
        assert cmd(TOOL,'--print-rpath','--set-rpath',value,'--output',second,base)==prev.encode()+b'\n'
        data=out.read_bytes();assert data==second.read_bytes()
        assert cmd(TOOL,'--set-rpath',value,'--output',second,out)==b'' and data==second.read_bytes()
        assert place(data,None)==value.encode() and value.encode() in cmd('readelf','-dW',out)
        assert cmd(SELECTED,'--print-rpath',out)==value.encode()+b'\n'
        assert cmd('nm','-D',out)==cmd('nm','-D',f)
        listing=lambda path:[x for x in cmd('nm','-a',path).splitlines() if x.split()[-1] not in (b'.dynstr',b'.dynsym')]
        assert listing(out)==listing(f)
        for n in ('.dynstr','.dynsym'):
            assert f'{info(data)[n][1][3]:016x} r {n}'.encode() in cmd('nm','-a',out)
        lines=cmd('strings',out).splitlines();counts=[sum(s in l for l in lines) for s in (b'a_symbol_name',b'XXXXXXXX')]
        assert counts==[3,int(target=='longer')] and locations(data)==locations(orig)
        expected=orig if base==f else base.read_bytes()
        check_geometry(expected,data)
        read(base,out,value,'false')
        print(target,digest(data),len(data),counts,coords(data),'nm -D, print, repeat identical')

def linked(d, aligned=False):
    asm=M['ASM']
    for fn,ref in [('get_rela','rela_byte'),('get_plt','plt_byte'),('get_sym','sym_byte')]:
        asm+=M['ASM'].replace('private_path',fn).replace('path_byte',ref)
    (d/'get.S').write_text(asm)
    cmd('gcc','-fPIC','-c','get.S','-o','get.o',cwd=d)
    (d/'provider.ver').write_text('PROV_1 { global: supplied; local: *; };\n')
    (d/'client.ver').write_text('CLIENT_1 { global: foo; a_symbol_name; get_*; private_path; at_old_index; watched; local: *; };\n')
    for dirname,value in [('a_symbol_name',23),('new-provider',47)]:
        (d/dirname).mkdir()
        (d/'provider.c').write_text('int supplied(void){return %s;}\n'%value)
        cmd('gcc','-shared','-fPIC','provider.c','-Wl,-soname,libprovider.so',*([] if aligned else ['-Wl,--version-script=provider.ver']),
            '-o',d/dirname/'libprovider.so',cwd=d)
    (d/'client.c').write_text('''#include <link.h>
int a_symbol_name;
unsigned char watched[14];
extern int supplied(void);
int foo(void){return supplied()+a_symbol_name;}
const unsigned char *at_old_index(void) {
    for (const ElfW(Dyn) *p = _DYNAMIC; p->d_tag != DT_NULL; ++p) {
        if (p->d_tag == DT_STRTAB) return (const unsigned char *)p->d_un.d_ptr + ORIGINAL_INDEX;
    }
    return 0;
}
''')
    (d/'align.ld').write_text('SECTIONS { . = ALIGN(1024); } INSERT BEFORE .init;')
    f=d/'client.so';idx=0
    for _ in range(4):
        cmd('gcc','-shared','-fPIC','-g','-O2',f'-DORIGINAL_INDEX={idx}','-fuse-ld=bfd','-Wl,--hash-style=both,--disable-new-dtags,-rpath=a_symbol_name',
            *(['-Wl,-T,align.ld'] if aligned else ['-Wl,--version-script=client.ver']),f'-Wl,--defsym,path_byte=ADDR(.dynstr)+{idx}',
            '-Wl,--defsym,sym_byte=ADDR(.dynstr)-14','-Wl,--defsym,rela_byte=ADDR(.rela.dyn)',
            '-Wl,--defsym,plt_byte=ADDR(.rela.plt)','get.o','client.c','-L'+str(d/'a_symbol_name'),'-lprovider','-o',f,cwd=d)
        j=M['pool'](f)[1]
        if j==idx:break
        idx=j
    raw=d/'stripped.so'
    cmd('objcopy','--strip-symbol=path_byte','--strip-symbol=sym_byte','--strip-symbol=rela_byte','--strip-symbol=plt_byte',f,raw)
    src=raw.read_bytes();info0=info(src);syidx,sy=info0['.dynsym'];pi,ps=info0['.dynstr']
    assert sy[3]+sy[5]==ps[3]
    if not aligned: assert all(n in info0 for n in ['.gnu.hash','.hash','.gnu.version','.gnu.version_d','.gnu.version_r'])
    def register(data,addr):
        b=bytearray(data)
        for n in ('.symtab','.dynsym'):
            secs=M['sections'](data)[2];_,s=info(data)[n];pool=secs[s[6]]
            a,=(a for a in range(s[4],s[4]+s[5],24)
                if data.startswith(b'watched\0',pool[4]+struct.unpack_from('<I',data,a)[0]))
            struct.pack_into('<HQQ',b,a+6,syidx,addr,14)
        return bytes(b)
    obs="""import ctypes as c,sys
l=c.CDLL(sys.argv[1],mode=int(sys.argv[2]))
dl=c.CDLL(None);dl.dlvsym.argtypes=[c.c_void_p,c.c_char_p,c.c_char_p];dl.dlvsym.restype=c.c_void_p
if len(sys.argv)==3:
 v=dl.dlvsym(l._handle,b'foo',b'CLIENT_1')
 assert v and not dl.dlvsym(l._handle,b'foo',b'ABSENT_VERSION')
 assert c.CFUNCTYPE(c.c_int)(v)()==l.foo()
print(l.foo(),end=' ')
for fn in (l.private_path,l.get_rela,l.get_plt,l.get_sym):
 fn.restype=c.c_void_p
 print(c.string_at(fn(),14).hex(),end=' ')
print(bytes((c.c_ubyte*14).in_dll(l,'watched')).hex(),end=' ')
l.at_old_index.restype=c.c_void_p
print(c.string_at(l.at_old_index(),14).hex())
"""
    if aligned:
        from forward import beyond
        result=d/'padded-result.so';repeat=d/'padded-repeat.so'
        _,plt=info0['.rela.plt']
        assert info0['.init'][1][4]-plt[4]-plt[5]==528
        result.write_bytes(beyond(src,b'$ORIGIN/new-provider'))
        longer='$ORIGIN/new-provider/../new-provider'
        cmd(SELECTED,'--set-rpath',longer,'--output',repeat,result)
        assert place(repeat.read_bytes(),None)==longer.encode()
        for mode in (os.RTLD_LAZY,os.RTLD_NOW):
            original,one,two=[cmd(sys.executable,'-c',obs,f,str(mode),'unversioned',cwd=d).decode().split() for f in (raw,result,repeat)]
            assert [original[0],one[0],two[0]]==['23','47','47'] and original[1:]==one[1:]==two[1:]
            print('aligned directly after old relocation tables and repeated ordinary edit',mode,original,one,two)
        return
    for declared in (False,True):
        original=d/'source.so';target=d/'result.so'
        b=register(src,ps[3]-14) if declared else src
        original.write_bytes(b);target.write_bytes(place(b,b'$ORIGIN/new-provider'))
        before=after=None
        for mode in [os.RTLD_LAZY,os.RTLD_NOW]:
            a,z=[cmd(sys.executable,'-c',obs,f,str(mode),cwd=d).decode().split() for f in (original,target)]
            assert a[0]=='23' and z[0]=='47' and a[1:4]==z[1:4]
            assert (a[4]==z[4])==declared
            if declared: assert a[4]==a[5]==z[5]
            assert a[6]==a[1] and z[6]!=a[6]
            if before: assert a==before and z==after
            before,after=a,z
        nb=target.read_bytes()
        check_geometry(b,nb)
        assert cmd('nm','-D','--with-symbol-versions',target)==cmd('nm','-D','--with-symbol-versions',original)
        for key in (b'PROV_1',b'CLIENT_1',b'libprovider.so'):
            assert key in cmd('readelf','-VW',target)
        print('versioned DSO, declared',declared,'lazy/eager',before,'->',after,coords(nb))
        selected_out=d/'selected.so'
        cmd(SELECTED,'--set-rpath','$ORIGIN/new-provider','--output',selected_out,original)
        q=cmd(sys.executable,'-c',obs,selected_out,str(os.RTLD_NOW),cwd=d).decode().split()
        assert q[0]=='47' and q[1:]==before[1:]
        print('selected package',declared,'all original-address and active-pool-index reads retained',q)
        if declared:
            unchecked=place(b,b'$ORIGIN/new-provider',check_objects=False)
            target.write_bytes(unchecked)
            a=cmd(sys.executable,'-c',obs,target,str(os.RTLD_NOW),cwd=d).decode().split()
            assert a[4]==a[5]!=before[4]
            print('disable declared read selection',a)

if __name__=='__main__':
    with TemporaryDirectory(prefix='patchelf-pool-probe-') as tmp:
        d=Path(tmp);stock(d);linked(d)
        from forward import beyond
        try: beyond((d/'tests/libshared-rpath.so').read_bytes(),LONG.encode())
        except ValueError as e: assert str(e)=='occupied after original PLT array'
        else: raise AssertionError('stock .init overwrote candidate')
        padded=d/'aligned';padded.mkdir();linked(padded,True)
