"""Run real version clears and read the exported object by name in each fresh process."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tarfile

editor, work = map(lambda s: Path(s).resolve(), sys.argv[1:])
here = Path(__file__).resolve().parent
work.mkdir()
with tarfile.open(here.parent/'recorded-files.tar.gz') as archive:
    archive.extractall(work, filter='data')
def run(*argv):
    return subprocess.run(argv,cwd=work,capture_output=True,text=True)
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def guest(path):
    code = 'import ctypes,sys; x=ctypes.CDLL(sys.argv[1]);print(x.answer(),ctypes.c_uint16.in_dll(x,"second_need").value)'
    result = run(sys.executable,'-c',code,path)
    result.check_returncode()
    return [int(v) for v in result.stdout.split()]
run(sys.executable,here/'make.py').check_returncode()
rows = []
for kind in ('alias','adjacent','runtime-only'):
    src = work/(kind+'.so')
    for name in ('api','anchor','absent'):
        dst = work/(kind+'-'+name+'.so')
        dst.write_bytes(b'destination marker')
        edit = run(editor,'--clear-symbol-version',name,'--output',dst,src)
        rows.append(dict(source=kind,input=sha(src),name=name,before=guest(src),rc=edit.returncode,
                         error=edit.stderr.strip(),unchanged=dst.read_bytes()==b'destination marker',
                         output=sha(dst),after=guest(dst) if edit.returncode==0 else None))
result = dict(editor=sha(editor),cases=rows)
if rows[0]['rc']==0:
    dst=work/'alternate.so'
    trace=run(sys.executable,here/'alternate.py',work/'alias-api.so',dst)
    trace.check_returncode()
    result['alternate']=dict(note=trace.stdout.strip(),sha256=sha(dst),native=guest(dst))
print(json.dumps(result,indent=2))
