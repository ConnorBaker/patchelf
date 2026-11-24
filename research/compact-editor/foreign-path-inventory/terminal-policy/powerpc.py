"""Compare separate PPC ABI support with the same implementation plus terminal insertion."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'active-storage'))
from terminal_eof import ELF, INTERP, RUNPATH, sources


def verify(before, after, qemu, ld, libc, d):
    (d/'lib').mkdir(); (d/'foo').mkdir()
    shutil.copyfile(ld,d/'lib/ld.so.1'); (d/'lib/ld.so.1').chmod(0o755)
    (d/INTERP[1:]).symlink_to('ld.so.1')
    provider=d/'foo/libc.so.6'
    shutil.copyfile(libc,provider)
    receipt={}
    for label,original in sources().items():
        src, out = d/'source', d/'output'
        src.write_bytes(original); src.chmod(0o755)
        def run(*args):
            return subprocess.run(args,capture_output=True,timeout=15,env={'LC_ALL':'C','PATH':os.defpath})
        def guest(file, old, eager):
            return run(qemu,'-L',d,*(['-E','LD_LIBRARY_PATH=/foo'] if old else []),*(['-E','LD_BIND_NOW=1'] if eager else []),file)
        answers=[guest(src,True,eager) for eager in (False,True)]
        assert all(p.returncode==0 for p in answers)
        receipt[label]={}
        for name,tool in [('abi-only',before),('abi-plus-terminal',after)]:
            hashes=[]
            for prints in ([],['--print-interpreter','--print-rpath']):
                out.write_bytes(b'sentinel'); out.chmod(0o755)
                edit=run(tool,'--page-size','4096',*prints,'--set-interpreter',INTERP,'--set-rpath',RUNPATH,'--output',out,src)
                assert edit.stdout==(b'/lib/ld.so.1\n\n' if prints else b'')
                ok = label=='official' or name=='abi-plus-terminal'
                assert (edit.returncode==0)==ok,(label,name,edit)
                if not ok:
                    assert out.read_bytes()==b'sentinel'
                    continue
                assert run(tool,'--print-rpath',out).stdout==RUNPATH.encode()+b'\n'
                assert run(tool,'--print-needed',out).stdout==b'libc.so.6\n'
                assert run(tool,'--print-interpreter',out).stdout==INTERP.encode()+b'\n'
                e=ELF(out.read_bytes())
                cells=e.rows(e.body('.dynamic'))
                assert cells[0 if label=='official' else -1][0]==29
                assert all((p.returncode,p.stdout)==(0,answers[i].stdout) for i,p in enumerate(guest(out,False,eager) for eager in (False,True)))
                held=d/'held'; provider.rename(held)
                try: assert guest(out,False,False).returncode==127
                finally: held.rename(provider)
                hashes.append(hashlib.sha256(out.read_bytes()).hexdigest())
            assert len(set(hashes))<=1
            receipt[label][name]=[hashes[0] if hashes else None, [p.stdout.hex() for p in answers]]
    return receipt


if __name__=='__main__':
    with TemporaryDirectory(prefix='terminal-path-powerpc-') as d:
        print(json.dumps(verify(*(Path(x).resolve() for x in sys.argv[1:]), Path(d)),indent=2))
