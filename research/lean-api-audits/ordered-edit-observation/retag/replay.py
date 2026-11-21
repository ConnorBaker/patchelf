"""Check the versioned executable and both unversioned AArch64 provider packages."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
repo = HERE.parents[3]
# alias_sequence imports its own adjacent replay module by the name 'replay'.
sys.path.insert(0, str(repo / 'research/production-cli-parity/dual-path-provider'))
from alias_sequence import make_package, lookup, paths

def digest(b):
    return sha256(b).hexdigest()

def run(work, cpp):
    subprocess.run([sys.executable, HERE/'cases.py',work,cpp,repo], check=True)
    package = work/'providers'
    package.mkdir()
    library, images = make_package(package, True)
    report = []
    for case in ['distinct','same','shared','package-separate','package-shared']:
        src, out = work/case, work/(case+'.out')
        spelling = '$ORIGIN/a'
        if case.startswith('package-'):
            spelling = 'old'
            src.write_bytes(images[case.removeprefix('package-')])
            library.write_bytes(src.read_bytes())
            assert lookup(package) == (11,['old/libdemo.so'])
            subprocess.run([cpp,'--force-rpath','--set-rpath',spelling,'--output',work/(case+'.cpp'),src],check=True)
        if out.exists():
            out.unlink()
        proc = subprocess.run([Path(os.environ['SDK'])/'bin/lean','-DwarningAsError=true','--run',
                               HERE/'Cases.lean',src,out,spelling], capture_output=True, text=True)
        if proc.returncode:
            raise RuntimeError(f"{case} {proc.stdout} {proc.stderr}")
        expected = (work/(case+'.cpp')).read_bytes()
        assert out.read_bytes() == expected
        fresh = paths(expected)
        row = dict(case=case, source=digest(src.read_bytes()), output=digest(expected), observed=fresh,
                   qualifier=proc.stdout.strip())
        if case.startswith('package-'):
            library.write_bytes(out.read_bytes())
            assert fresh == [[29,'libdemo.so'],[15,'old'],[15,'old']]
            assert lookup(package) == (22,['libdemo.so/libdemo.so'])
            row.update(before=[11,'old/libdemo.so'],after=[22,'libdemo.so/libdemo.so'])
        report.append(row)
    return report

if __name__ == '__main__':
    print(json.dumps(run(*map(lambda x: Path(x).resolve(),sys.argv[1:])),indent=2))
