"""Replay caller and physical file results against old and new Lean imports."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import stat
import subprocess

here = Path(__file__).resolve().parent
parse = argparse.ArgumentParser()
for key in ('lean','old','new','files','out'):
    parse.add_argument('--'+key,required=True,type=Path)
parse.add_argument('--case',action='append',help='case label (may be repeated)')
args = parse.parse_args()
files = {key: Path(val).resolve() for key,val in json.loads(args.files.read_text()).items()}
root = args.out.resolve()
root.mkdir()
lean = args.lean.resolve()
def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()
def mode(file):
    return stat.S_IMODE(file.stat().st_mode)
for key, case in json.loads((here/'matrix.json').read_text()).items():
    if args.case and key not in args.case:
        continue
    src = root/'source.so'
    out = root/'dest.so'
    original = files[case['input']]
    assert digest(original)==case['source'],(key,original)
    for imports in (args.old,args.new):
        shutil.copy2(original,src)
        out.write_bytes(case.get('sentinel','sentinel\n').encode())
        out.chmod(0o600)
        env = dict(os.environ,LEAN_PATH=str(imports.resolve()))
        env.pop('PATCHELF_DEBUG',None)
        argv = ['--force-rpath','--set-rpath',case['request'],'--output',out.name,src.name]
        if case['mode']=='debug':
            argv.insert(0,'--debug')
        if case['mode']=='env':
            env['PATCHELF_DEBUG']='1'
        ran = subprocess.run([lean,'--run',here/'Normal.lean',*argv],cwd=root,
                             env=env,text=True,capture_output=True,timeout=300)
        actual = [ran.returncode,ran.stdout,ran.stderr,digest(out)]
        assert actual==case['result'],(key,actual,case['result'])
        assert digest(src)==case['source']
        if 'modeBits' in case:
            assert mode(out)==case['modeBits']
    print(key,'pass',flush=True)
