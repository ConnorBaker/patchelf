"""Check CLEAR publication on missing and empty version tables and successive files."""
from pathlib import Path
import os, struct, subprocess, sys, tempfile


def check(tool,w,forced):
    clear='--clear-symbol-version'
    miss='no_such_symbol_in_package'
    tick=123456789
    def reset(name,data):
        p=w/name
        p.write_bytes(data);p.chmod(0o751);os.utime(p,ns=(tick,tick))
        return p
    def run(*args): return subprocess.run([tool,*args],cwd=w,capture_output=True)
    original=(w/'versioned').read_bytes()
    f=reset('first',original)
    assert run(clear,'__libc_start_main',f).returncode==0
    already=f.read_bytes()
    assert already!=original and subprocess.run([f]).returncode==0
    for args,writes in [((),False),(('--set-os-abi','System V'),False),(('--set-rpath','/first'),False),
                        ((clear,miss),forced),((clear,'__libc_start_main'),forced),
                        ((clear,miss,clear,miss,clear,'__libc_start_main'),forced)]:
        f=reset('first',already)
        assert run(*args,f).returncode==0 and f.read_bytes()==already
        assert (f.stat().st_mtime_ns!=tick)==writes and (f.stat().st_mode&0o777)==0o751
    src=reset('first',already);out=reset('out',b'sentinel')
    assert run(clear,miss,'--output',out,src).returncode==0 and out.read_bytes()==already
    assert src.stat().st_mtime_ns==tick and out.stat().st_mtime_ns!=tick
    assert original[4:6]==b'\x02\x01'
    table=struct.unpack_from('<Q',original,40)[0]
    stride,n,strings=struct.unpack_from('<HHH',original,58)
    rows=[struct.unpack_from('<IIQQQQIIQQ',original,table+i*stride) for i in range(n)]
    names=rows[strings][4]
    named={original[names+r[0]:].split(b'\0',1)[0]:(i,r) for i,r in enumerate(rows)}
    badfiles=[(w/'unversioned').read_bytes()]
    for role in (b'.dynstr',b'.dynsym',b'.gnu.version'):
        b=bytearray(original);b[names+named[role][1][0]]=ord('!')
        badfiles.append(b)
    for data in badfiles:
        bad=reset('bad',data);out=reset('out',b'sentinel');src=reset('first',already)
        assert run('--print-os-abi',clear,miss,'--output',out,bad).returncode and out.read_bytes()==b'sentinel'
        assert out.stat().st_mtime_ns==tick
        r=run('--print-os-abi',clear,miss,src,bad)
        assert r.returncode and r.stdout==b'System V\nSystem V\n' and src.read_bytes()==already
        assert (src.stat().st_mtime_ns!=tick)==forced
        assert bad.stat().st_mtime_ns==tick and bad.read_bytes()==data
    empty=bytearray(original)
    for role in (b'.dynsym',b'.gnu.version'):
        struct.pack_into('<Q',empty,table+named[role][0]*stride+32,0)
    f=reset('empty',empty)
    assert run(clear,miss,f).returncode==0 and f.read_bytes()==empty
    assert (f.stat().st_mtime_ns!=tick)==forced


def main(reference,baseline,candidate):
    with tempfile.TemporaryDirectory() as tmp:
        w=Path(tmp)
        for name,args,code in [('versioned',['-Wl,-rpath,/first'],b'int main(void){return 0;}'),
                               ('unversioned',['-shared','-fPIC','-nostdlib'],b'int answer(void){return 17;}')]:
            subprocess.run(['cc','-x','c','-',*args,'-o',w/name],input=code,check=True)
        for p,forced in ((reference,True),(baseline,False),(candidate,True)): check(p,w,forced)
    print('C++ and candidate publish misses/cleared hits, including zero ordinals; named-owner/effects checks passed')


if __name__=='__main__':
    main(*(str(Path(a).resolve()) for a in sys.argv[1:]))
