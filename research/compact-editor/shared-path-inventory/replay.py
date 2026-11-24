"""Replay the shared-rpath byte inventory and two independent glibc readers on Linux AArch64."""
import argparse
import hashlib
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT/'editor/tests'))
from comparison import sections

NAME = b'a_symbol_name'
LONG = 'a_very_big_rpath_that_is_larger_than_original'
READ = '''
import ctypes as c,sys
l=c.CDLL(sys.argv[1]); name=sys.argv[2]; n=int(sys.argv[3])
if name == 'direct':
    p=l.private_path; p.restype=c.c_void_p
    print(c.string_at(p(),n).hex())
else:
    b=(c.c_ubyte*n).in_dll(l,'a_symbol_name')
    print(bytes(b).hex(),l.foo())
'''
ASM = '''.text
.global private_path
.type private_path,%function
.hidden path_byte
private_path:
  adrp x0,path_byte
  add x0,x0,:lo12:path_byte
  ret
.size private_path,.-private_path
.section .note.GNU-stack,"",%progbits
'''


def cmd(*args):
    return subprocess.check_output(args)


def pool(file):
    b=file.read_bytes()
    ss=sections(b)[2]
    sym=next(s for s in ss if s[1]==11)
    st=ss[sym[6]]
    loc=b.index(NAME+b'\0',st[4],st[4]+st[5])
    record=next(p for p in range(sym[4],sym[4]+sym[5],sym[9]) if struct.unpack_from('<I',b,p)[0]==loc-st[4])
    return loc,loc-st[4],st[3]+loc-st[4],record,sym[6]


def pool_inventory(file):
    b=file.read_bytes(); ss=sections(b)[2]
    sym=next(row for row in ss if row[1]==11); st=ss[sym[6]]
    extent=b[st[4]:st[4]+st[5]]; covered=set()
    for row in range(sym[4],sym[4]+sym[5],sym[9]):
        index=struct.unpack_from('<I',b,row)[0]
        covered.update(range(index,extent.index(0,index)+1))
    previous=max((s[4]+s[5] for s in ss if s[1]!=8 and s[5] and s[4]+s[5]<=st[4]),default=0)
    following=min((s[4] for s in ss if s[1]!=8 and s[5] and s[4]>=st[4]+st[5]),default=len(b))
    names=ss[struct.unpack_from('<H',b,62)[0]][4]
    sites={}
    for pos in range(len(b)):
        if b.startswith(NAME+b'\0',pos):
            sites[hex(pos)]=[b[names+s[0]:b.index(0,names+s[0])].decode() for s in ss
                             if s[1]!=8 and s[4]<=pos<s[4]+s[5]]
    return st[5],len(covered),st[4]-previous,following-st[4]-st[5],sites


def check(ref, compact, official, d):
    src=d/'original.so'
    source=ROOT/'tests/shared-rpath.c'
    def build(output,*extra):
        cmd('cc','-g','-O2','-fPIC','-Wl,--disable-new-dtags','-shared','-Wl,-rpath=a_symbol_name',*extra,source,'-o',output)
    if official: shutil.copyfile(official,src)
    else:
        # The pinned suite records its DWARF compilation directory in the fixture digest.
        shutil.copy(source,d/source.name)
        original_dir='/tmp/patchelf-final-options.YWDr6j6L/src/tests'
        subprocess.run(['gcc',f'-fdebug-prefix-map={d}={original_dir}','-fpic','-g','-O2',
                        '-c',source.name,'-o','shared-rpath.o'],cwd=d,check=True)
        subprocess.run(['gcc','-fpic','-g','-O2','-Wl,--disable-new-dtags','-shared','-L.',
                        '-Wl,-rpath=a_symbol_name','-o',src,'shared-rpath.o'],cwd=d,check=True)
    tests=d/'tests'; tests.mkdir(); (d/'src').mkdir()
    shutil.copyfile(src,tests/'libshared-rpath.so')
    for tool,code in [(ref,0),(compact,1)]:
        link=d/'src/patchelf'; link.unlink(missing_ok=True); link.symlink_to(tool)
        result=subprocess.run(['sh','-e',ROOT/'tests/shared-rpath.sh'],cwd=tests,capture_output=True,text=True)
        assert result.returncode==code,(result.stdout,result.stderr)
        if code: assert 'Checking there are no Xs' in result.stdout and 'Rename the rpath to something shorter' not in result.stdout
    def inventory(file):
        lines=cmd('strings',file).splitlines()
        return sum(NAME in l for l in lines),sum(b'XXXXXXXX' in l for l in lines)
    n=inventory(src)[0]
    print('original',hashlib.sha256(src.read_bytes()).hexdigest(),inventory(src),pool_inventory(src))
    width,used,front,back,_=pool_inventory(src)
    assert width==used and front+back<len('shrt_rpth')+1
    profiles=[(compact,()),(ref,()),(ref,('--no-sort',)),(ref,('--no-clobber-old-sections',)),(ref,('--no-sort','--no-clobber-old-sections'))]
    for tool,flags in profiles:
        inventory_rows=[]
        for before,name,path in [(src,'long',LONG),(src,'short','shrt_rpth'),(d/'long','again',LONG+'__even_larger')]:
            out=d/name
            cmd(tool,*flags,'--set-rpath',path,'--output',out,before)
            assert cmd(tool,'--print-rpath',out)==path.encode()+b'\n' and NAME in cmd('nm','-D',out)
            inventory_rows.append(inventory(out))
            if tool==compact and name=='long': print('compact long inventory',pool_inventory(out))
        print(tool.name,flags,inventory_rows)
        copies=n+int(tool==compact or '--no-clobber-old-sections' in flags)
        extra=int('--no-clobber-old-sections' in flags)
        assert inventory_rows==[(copies,0),(copies,0),(copies+extra,1+extra)]
    _,k,va,record,section=pool(src)
    alias=d/'declared.so'
    raw=bytearray(src.read_bytes())
    struct.pack_into('<HQQ',raw,record+6,section,va,len(NAME)+1)
    alias.write_bytes(raw)
    asm=d/'private.S';asm.write_text(ASM)
    obj=d/'private.o';cmd('cc','-fPIC','-c',asm,'-o',obj)
    direct=d/'direct.so'
    for _ in range(3):
        build(direct,f'-Wl,--defsym,path_byte=ADDR(.dynstr)+{k}',obj)
        new=pool(direct)[1]
        if new==k: break
        k=new
    else: raise AssertionError('unstable source spelling')
    cmd('objcopy','--strip-symbol=path_byte',direct)
    assert b'path_byte' not in cmd('readelf','-sWr',direct)
    for before,reader in [(alias,'object'),(direct,'direct')]:
        def observe(file):
            return cmd(sys.executable,'-c',READ,file,reader,str(len(NAME)+1)).decode().split()[0]
        original=observe(before)
        assert original==(NAME+b'\0').hex()
        for tool,flags in profiles:
            out=d/'observed'
            cmd(tool,*flags,'--set-rpath',LONG,'--output',out,before)
            got=observe(out)
            print(reader,tool.name,flags,got)
            assert got == (original if tool==compact or '--no-clobber-old-sections' in flags else (b'Z'*(len(NAME)+1)).hex())


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('reference',type=Path);p.add_argument('compact',type=Path);p.add_argument('--original',type=Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='patchelf-shared-path-') as td:
        check(a.reference.resolve(),a.compact.resolve(),a.original,Path(td))
