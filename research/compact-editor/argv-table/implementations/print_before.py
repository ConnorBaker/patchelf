"""Check the interpreter print on a working copy, a later error, and a missing interpreter."""
from grouped import fixtures, run, sha, soname
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys
import tempfile

def check(root, tool):
    src, dso = root/'app.full',root/'dso.full'
    interp = run([tool,'--print-interpreter',src])
    assert interp.returncode==0 and interp.stdout.startswith('/')
    cases = [('success',src,'linux'),('bad-abi',src,'unknown-ABI'),
             ('writer-failure',src,'linux'),('missing-interpreter',dso,'linux')]
    rows = []
    for role,source,abi in cases:
        home = root/'moved'
        lib = home/'lib'/soname
        lib.parent.mkdir(parents=True)
        shutil.copy2(dso,lib)
        out = home/'edited'
        out.write_bytes(b'sentinel')
        out.chmod(0o755)
        os.utime(out,ns=(946684800000000000,946684800000000000))
        dest=home if role=='writer-failure' else out
        p=run([tool,'--print-interpreter','--set-os-abi',abi,'--output',dest,source])
        if role=='success':
            quiet=home/'quiet'
            assert run([tool,'--set-os-abi',abi,'--output',quiet,src]).returncode==0
            assert quiet.read_bytes()==out.read_bytes()
            assert len(out.read_bytes())==len(src.read_bytes()) and out.read_bytes()[7]==3
            assert [i for i,(a,b) in enumerate(zip(out.read_bytes(),src.read_bytes())) if a!=b]==[7]
            assert run([out]).stdout=='provider 73\n'
            lib.unlink()
            assert run([out]).returncode==127
        else:
            assert out.read_bytes()==b'sentinel' and out.stat().st_mtime_ns==946684800000000000
        assert p.returncode==int(role!='success') and p.stdout==('' if role=='missing-interpreter' else interp.stdout)
        rows.append(dict(case=role,code=p.returncode,stdout=p.stdout,stderr=p.stderr.replace(str(root),'<fixture>'),file=sha(out)))
        shutil.rmtree(home)
    return rows

if __name__=='__main__':
    dst,*tools=map(Path,sys.argv[1:])
    with tempfile.TemporaryDirectory(prefix='patchelf-print-law.') as tmp:
        root=Path(tmp)
        subprocess.run(['sh',fixtures],cwd=root,check=True)
        products={sha(t):check(root,t.resolve()) for t in tools}
        result=dict(source=sha(root/'app.full'),provider=sha(root/'dso.full'),products=products)
    dst.write_text(json.dumps(result,indent=2)+'\n')
