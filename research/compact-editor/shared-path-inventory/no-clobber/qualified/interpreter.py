"""Run each actual PT_INTERP and inspect it from a private GNU PIE that reads its own file."""
import os
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

def check(root, cpp, qualified):
    source=runpy.run_path(str(root/'research/compact-editor/shared-path-inventory/no-clobber/executable-kind/replay.py'))
    with TemporaryDirectory(prefix='patchelf-interp-pair-') as tmp:
        d=Path(tmp)
        before=d/'ld0';after=d/'ld1'
        loader='/lib/ld-linux-aarch64.so.1'
        for alias in [before,after]:alias.symlink_to(loader)
        for label,flag in [('normal',[]),('section-at-0x4000',['-Wl,--section-start=.interp=0x4000'])]:
            src=d/'original'
            subprocess.run(['cc','-fPIE','-pie','-fuse-ld=bfd',*flag,f'-Wl,--dynamic-linker={before}',
                            '-x','c','-','-o',src],input=source['GUEST'],text=True,check=True)
            off,old=source['interp'](src.read_bytes())
            assert old==os.fsencode(before)
            def observe(file):
                q=subprocess.run([file,str(off),before],capture_output=True)
                assert q.returncode==23
                return int(q.stdout)
            assert observe(src)==1
            for tool,flags,expect in [(cpp,[],0),(cpp,['--no-clobber-old-sections'],int(bool(flag))),
                                      (qualified,[],0),(qualified,['--no-clobber-old-sections'],1)]:
                buf=[]
                for query in [[],['--print-interpreter']]:
                    out=d/'edited'
                    got=subprocess.check_output([tool,*flags,*query,'--set-interpreter',after,'--output',out,src])
                    assert got==(old+b'\n' if query else b'')
                    buf.append(out.read_bytes())
                    _,active=source['interp'](buf[-1])
                    assert active==os.fsencode(after)
                assert buf[0]==buf[1]
                before.unlink()
                assert observe(out)==expect
                before.symlink_to(loader)
                after.unlink()
                try:
                    observe(out)
                except FileNotFoundError:
                    pass
                else:
                    raise AssertionError('edited program started without its requested interpreter')
                after.symlink_to(loader)
                print(label,'upstream' if tool==cpp else 'qualified',bool(flags),'old offset',off,
                      'guest read',expect,'new interpreter required')
if __name__=='__main__':
    check(*[Path(p).resolve() for p in sys.argv[1:]])
