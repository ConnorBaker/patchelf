"""Run CLANG LLD QEMU_I386 I386_LD SELECTED MASKED as six positional arguments."""
from pathlib import Path
import hashlib
import json
import resource
import shutil
import struct
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
short='/ldshort'
long='/lib/ld-linux-aarch64.so.1'
old=b'/lib/ld-linux.so.2'
sha=lambda b: hashlib.sha256(b).hexdigest()
u32=lambda b,p: struct.unpack_from('<I',b,p)[0]
u16=lambda b,p: struct.unpack_from('<H',b,p)[0]


def geometry(b):
    assert b[:6]==b'\x7fELF\x01\x01' and u16(b,16)==3 and u16(b,18)==3
    ps=[struct.unpack_from('<8I',b,u32(b,28)+32*i) for i in range(u16(b,44))]
    ss=[struct.unpack_from('<10I',b,u32(b,32)+40*i) for i in range(u16(b,48))]
    interp,=[p for p in ps if p[0]==3]
    dyn,=[p for p in ps if p[0]==2]
    rows={u32(b,p):(p,u32(b,p+4)) for p in range(dyn[1],dyn[1]+dyn[4],8)}
    rel,=[s for s in ss if s[1]==9]
    assert (rel[3],rel[5],rows[0x6ffffffa][1])==(rows[17][1],8,1)
    assert u32(b,rel[4]+4)==8  # symbol zero, R_386_RELATIVE
    target=u32(b,rel[4])
    backing,=[p for p in ps if p[0]==1 and p[2]<=target< p[2]+p[4]]
    return interp,backing[1]+target-backing[2],rel[4],rows[0x6ffffffa][0]+4


def replay(cc,ld,qemu,loader,selected,masked,d):
    def run(argv):
        return subprocess.run(argv,cwd=d,capture_output=True)
    shutil.copy2(here/'main.c',d/'main.c')
    for cmd in ([cc,'--target=i386-linux-gnu','-O2','-ffreestanding','-fPIE','-fno-stack-protector','-c','main.c','-o','main.o'],
                [ld,'-m','elf_i386','-pie','-dynamic-linker',old,'--export-dynamic','-o','base','main.o']):
        r=run(cmd); assert not r.returncode,r
    root=d/'guest'
    for spelling in (old.decode(),short,long):
        path=root/spelling.lstrip('/')
        path.parent.mkdir(parents=True,exist_ok=True)
        shutil.copy2(loader,path)
    def guest(f): return run([qemu,'-L',root,f])
    b=(d/'base').read_bytes()
    interp,slot,rel,count=geometry(b)
    assert b[interp[1]:interp[1]+interp[4]]==old+b'\0'
    result={'base':sha(b),'selected':sha(selected.read_bytes()),'masked':sha(masked.read_bytes()),
            'loader':sha(loader.read_bytes()),'relocation':hex(u32(b,rel)),'cases':[]}
    for index in (0,8,16,17,18):
        data=bytearray(b)
        struct.pack_into('<I',data,slot,interp[2]+index)
        f=d/'in'; f.write_bytes(data); f.chmod(0o755)
        src=guest(f)
        assert (src.stdout,src.returncode,src.stderr)==(old[index:],len(old)-index,b'')
        case={'index':index,'source':sha(data),'stdout':src.stdout.decode(),'exit':src.returncode}
        if index==16:
            no=bytearray(data)
            for pos in (rel+4,count): struct.pack_into('<I',no,pos,0)
            x=d/'no-relocation'; x.write_bytes(no); x.chmod(0o755)
            lost=guest(x)
            assert lost.returncode==-11 and not lost.stdout
            case['without_relocation_exit']=lost.returncode
        for spelling in (short,long):
            results=[]
            for editor in (selected,masked):
                out=d/'out'; out.write_bytes(b'sentinel');out.chmod(0o755)
                issue=run([editor,'--set-interpreter',spelling,'--output',out,f])
                r=run([editor,'--print-interpreter',out])
                assert (issue.returncode,issue.stdout,issue.stderr)==(0,b'',b'')
                assert (r.returncode,r.stdout,r.stderr)==(0,spelling.encode()+b'\n',b'')
                blob=out.read_bytes()
                p,newslot,_,_=geometry(blob)
                assert blob[p[1]:p[1]+p[4]]==spelling.encode()+b'\0' and u32(blob,newslot)==interp[2]+index
                g=guest(out)
                expected=old[index:]
                if spelling==short and index==0: expected=short.encode()
                elif editor==masked: expected=expected[:1]
                assert (g.stdout,g.returncode,g.stderr)==(expected,len(expected),b''),(index,spelling,editor,g)
                results.append(dict(file=sha(blob),size=len(blob),interp_pos=p[1],stdout=g.stdout.decode(),exit=g.returncode))
            case[spelling]=results
        result['cases'].append(case)
    return result


if __name__=='__main__':
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    with tempfile.TemporaryDirectory(prefix='interp-relocated-cstring-') as d:
        print(json.dumps(replay(*(Path(p).resolve() for p in sys.argv[1:]),Path(d)),indent=2))
