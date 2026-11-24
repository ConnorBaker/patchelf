"""Exercise public shrink on real GNU ELF32/64 requesters of both byte orders."""
import os
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
from replay import run


def check(tools, root):
    for wide,big in [(1,False),(2,False),(1,True),(2,True)]:
        d=root/f'{wide}-{big}'
        a,b=d/'first',d/'second'
        a.mkdir(parents=True)
        b.mkdir()
        lib='libabifixture.so'
        asm,obj=d/'package.s',d/'package.o'
        asm.write_text('.globl package_value\n.type package_value,%function\npackage_value:\n mov w0,31\n ret\n')
        em='aarch64linux'+('32' if wide==1 else '')+('b' if big else '')
        abi='ilp32' if wide==1 else 'lp64'
        assert run('as','-mabi='+abi,'-EB' if big else '-EL','-o',obj,asm).returncode == 0
        assert run('ld','-m',em,'-shared','-soname',lib,'-o',b/lib,obj).returncode == 0
        src=d/'guest.so'
        assert run('ld','-m',em,'-shared','--no-as-needed','-rpath',f'{a}:{b}',
                   '-L'+str(b),'-labifixture','-o',src,obj).returncode == 0
        src_id=src.read_bytes()[4:6]
        assert src_id == bytes((wide,2 if big else 1))
        # Each changed field varies separately; e_machine bytes always match.
        for change in (None,4,5):
            raw=bytearray((b/lib).read_bytes())
            if change is not None: raw[change]=3-raw[change]
            (a/lib).write_bytes(raw)
            for i,tool in enumerate(tools):
                out=d/'out'
                r=run(tool,'--shrink-rpath','--output',out,src)
                assert r.returncode == 0,(src_id,change,r.stderr)
                path=run(tool,'--print-rpath',out)
                assert path.returncode == 0 and path.stdout == os.fsencode(
                    b if (change==4 and i>=2) or (change==5 and i==3) else a)+b'\n',(src_id,change,path.stdout)


if __name__ == '__main__':
    with TemporaryDirectory(prefix='shrink-identity-') as work:
        check([Path(p).resolve() for p in sys.argv[1:]], Path(work))
    print('Four native GNU file layouts and three provider-identity cases matched for the supplied editors.')
