"""Run independent source, command, and glibc observations on the 599 kernel-bound interpreter."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check(installed,root,run,lean,record=None,existing=None):
    path = existing or root
    runpy.run_path(str(HERE/'fixtures.py'))['generate'](path,installed)
    double=bytearray((path/'43-end').read_bytes());double[1048719]=171;(path/'43-double').write_bytes(double)
    sources=['43','40','43-mid','43-end','43-null-end','40-mid','43-mark','43-double']
    def trial(n):
        f=path/n;o=path/('final-'+n);expect={'43-mark':'source','43-double':'coverage'}.get(n,'accepted')
        if existing is None:text=run(lean,'--run','CoverCase.lean',f,o,expect)
        else:
            assert (path/('status-'+n)).read_text().strip()=='0'
            text=(path/('result-'+n+'.log')).read_text().strip()
        return n,dict(source=digest(f),report=text,destination=digest(o) if expect=='accepted' else None)
    with ThreadPoolExecutor(max_workers=3) as ex:observed=dict(ex.map(trial,sources))
    def loader(p):
        with tempfile.TemporaryDirectory(prefix='zstd-loader-',dir='/tmp') as tmp:
            f=Path(tmp)/'issued.so';shutil.copyfile(p,f)
            out=subprocess.check_output([sys.executable,'-c',
                'import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).ZSTD_versionNumber())',str(f)],text=True)
            assert int(out)==10507
            return int(out)
    diag={}
    for n in ['43-mark','43-null','43-null-end']:
        f=path/n
        raw,published,restored=[root/(n+'-'+w) for w in ('stored','issued','restored')]
        text=run(lean,'--run','Examine.lean',f,raw,restored,published)
        assert restored.read_bytes()==published.read_bytes()
        diag[n]=dict(source=digest(f),body=digest(raw),restored=digest(restored),issued=digest(published),report=text,
                     sourceGlibc=loader(f),issuedGlibc=loader(published))
    result=dict(artifact=installed.name,artifactSHA=digest(installed),requestHex=b'$ORIGIN/../lib'.hex(),originals=observed,raw=diag)
    if record:(record/'controls.json').write_text(json.dumps(result,indent=2)+'\n')
    else:assert result==json.loads((HERE/'controls.json').read_text())
