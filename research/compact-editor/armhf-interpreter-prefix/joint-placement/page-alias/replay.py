"""Replay with EDITOR QEMU_I386 I386_LD I386_LIBC as positional arguments."""
import hashlib
import json
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
fixtures = here.parents[4] / 'tests/no-rpath-prebuild'
interpreter = '/lib/ld-linux-aarch64.so.1'
path = '/foo:/bar:/xxxxxxxxxxxxxxx'
options = ['--page-size','4096','--set-interpreter',interpreter,'--set-rpath',path]
pages = (4096,8192,16384,32768,65536)
word = lambda b, at: struct.unpack_from('<I', b, at)[0]
half = lambda b, at: struct.unpack_from('<H', b, at)[0]
sha = lambda b: hashlib.sha256(b).hexdigest()


def loads(b):
    table = word(b,28)
    return [r for i in range(half(b,44))
            if (r := struct.unpack_from('<8I',b,table+32*i))[0] == 1]


def origin(ps, va, q):
    for _,off,start,_,n,m,flags,_ in reversed(ps):
        if m and start//q <= va//q <= (start+m-1)//q:
            if not n or (m > n and va >= start+n):
                return ('bss',0)
            return ('file',(off//q)*q+va-(start//q)*q)
    return ('absent',0)


def byte(b, ps, va, q):
    kind,off = origin(ps,va,q)
    if kind != 'file':
        return (kind,0 if kind=='bss' else None)
    if off<len(b):
        return ('file',b[off])
    return ('eof-zero',0) if off//q == (len(b)-1)//q else ('past-eof-page',None)


def source(base, va, registered):
    b=bytearray(base)
    entry=word(b,24)-0x8048000
    b[entry:entry+14]=b'\x0f\xb6\x1d'+struct.pack('<I',va)+b'\xb8\x01\x00\x00\x00\xcd\x80'
    if registered:
        symtab=next(s for i in range(half(b,48)) if word(b,(s:=word(b,32)+40*i)+4)==2)
        sym=word(b,symtab+16)+16*44
        assert b[sym+12]%16==1 and word(b,sym+8)==0
        struct.pack_into('<II',b,sym+4,va,1)
        struct.pack_into('<H',b,sym+14,0xfff1)  # SHN_ABS
    return bytes(b)


def main(editor, qemu, ld, libc, work):
    root = work/'guest'
    (root/'lib').mkdir(parents=True)
    shutil.copy(ld,root/'lib/ld-linux.so.2')
    shutil.copy(ld,root/interpreter[1:])
    shutil.copy(libc,root/'lib/libc.so.6')

    def run(args):
        return subprocess.run(args,env={'LC_ALL':'C'},capture_output=True)
    def edit(b):
        src,dest=work/'input',work/'output'
        src.write_bytes(b)
        src.chmod(0o755)
        dest.write_bytes(b'sentinel')
        dest.chmod(0o755)
        p=run([editor,*options,'--output',dest,src])
        assert p.stdout==b''
        if p.returncode:
            assert p.returncode==1 and dest.read_bytes()==b'sentinel'
            return None,p.stderr.decode().strip()
        assert not p.stderr
        for opt,expected in [('--print-interpreter',interpreter),('--print-rpath',path)]:
            assert run([editor,opt,dest]).stdout==expected.encode()+b'\n'
        return dest.read_bytes(),None
    def guest(b):
        f=work/'exec'
        f.write_bytes(b)
        f.chmod(0o755)
        p=run([qemu,'-L',root,f])
        assert not p.stderr and not p.stdout
        return p.returncode

    meta={'editor':sha(editor.read_bytes()),'ld':sha(ld.read_bytes()),'libc':sha(libc.read_bytes()),
          'qemu_version':run([qemu,'--version']).stdout.decode().splitlines()[0], 'options':options}
    for abi in ('i386','armhf'):
        b=(fixtures/f'no-rpath-{abi}').read_bytes()
        out,err=edit(b)
        assert out and not err
        ps=loads(b)
        new=loads(out)[-1][2]
        qs=[q for q in pages if all(r[1]%q==r[2]%q for r in ps)]
        assert qs==([4096] if abi=='i386' else [4096,8192,16384,32768])
        assert all(origin(ps,new,q)[0]=='absent' for q in qs)
        meta[abi]={'input':sha(b),'output':sha(out),'source_size':len(b),'page_sizes':qs,
                   'new_load':new,'new_pht':word(out,28)}
        if abi=='armhf':
            assert [byte(b,ps,0xa000,q)[0] for q in qs]==['absent','absent','eof-zero','eof-zero']
            meta[abi]['old_0xa000']=[byte(b,ps,0xa000,q) for q in qs]

    base=(fixtures/'no-rpath-i386').read_bytes()
    cases=[]
    for j in range(3):
        va=0x804901c+j
        assert origin(loads(base),va,4096)==('file',28+j)
        for registered in [False,True]:
            b=source(base,va,registered)
            original=guest(b)
            assert original==b[28+j]
            out,err=edit(b)
            item={'va':hex(va),'enrolled':registered,'source':sha(b),'source_exit':original}
            if out is None:
                assert registered and j==1 and 'no private LOAD-backed interpreter range' in err
                item['refusal']=err
                padded=b.ljust(65536,b'\0')
                assert guest(padded)==original
                out,err=edit(padded)
                assert out and not err and word(out,28)==65536
                ps=loads(b)
                # Both original LOADs own one 4KiB page each. Compare complete
                # original pages, including file bytes before nominal p_vaddr and BSS.
                old_pages=range(0x8048000,0x804a000)
                assert all(byte(b,ps,a,4096)==byte(padded,ps,a,4096) for a in old_pages)
                fresh=loads(out)
                changed=[a for a in old_pages if byte(b,ps,a,4096)!=byte(out,fresh,a,4096)]
                tails=[a for a in changed if all(not r[2]<=a<r[2]+r[5] for r in ps)]
                item.update(padded=sha(padded),changed_old_page_bytes=len(changed),
                            changed_outside_nominal_extents=len(tails),
                            first_changed_outside_nominal=hex(tails[0]) if tails else None)
            target=guest(out)
            assert target==out[28+j] and (not registered or target==original)
            assert (word(out,28)==8244 if registered and j==0 else True)
            item.update(result=sha(out),size=len(out),phoff=word(out,28),result_exit=target)
            cases.append(item)
    # The mapped partial page after EOF has a value where a file read has none.
    va=0x804b000+len(base)
    past=[]
    for registered in (False,True):
        b=bytearray(source(base,va,registered))
        last=len(b)-1
        i=word(b,28)+7*32
        assert word(b,i)==0x6474e551  # repurpose GNU_STACK
        struct.pack_into('<8I',b,i,1,last,va-1,va-1,1,1,4,4096)
        b=bytes(b)
        assert byte(b,loads(b),va,4096)==('eof-zero',0)
        assert (guest(b),guest(b+b'\x55'))==(0,85)
        out,err=edit(b)
        item={'enrolled':registered,'source':sha(b),'source_exit':0,'nonzero_extension_exit':85}
        if registered:
            assert out is None and 'no private LOAD-backed interpreter range' in err
            item.update(refusal=err,padded=sha(b+b'\0'))
            assert guest(b+b'\0')==0
            out,err=edit(b+b'\0')
        assert out and not err and guest(out)==0 and byte(out,loads(out),va,4096)==('file',0)
        past.append(dict(item,result=sha(out),result_exit=0,phoff=word(out,28)))
    meta['partial_eof_page']=past
    meta['cases']=cases
    return meta


if __name__=='__main__':
    with tempfile.TemporaryDirectory(prefix='patchelf-page-alias-') as temp:
        print(json.dumps(main(*(Path(p).resolve() for p in sys.argv[1:]),Path(temp)),indent=2))
