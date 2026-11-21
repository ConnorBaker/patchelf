"""Exercise the two public research commands from outside the source checkout."""
import argparse, subprocess, sys, tempfile
from pathlib import Path

here=Path(__file__).resolve().parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(here.parent.parent/'independent-readers'))
from fixture import generate

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('sdk',type=Path)
parser.add_argument('--lower',type=Path)
args=parser.parse_args()
cmd=[sys.executable,here.parent/'replay.py',args.sdk.resolve()]
if args.lower: cmd.extend(['--lower',args.lower.resolve()])
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp); at,_=generate(d)
    src=(d/'split').read_bytes()
    expected=bytearray(src); expected[at]=15
    for flag in ('--apply-tag','--apply-stored'):
        out=d/'published';out.write_bytes(b'sentinel');out.chmod(0o751)
        result=subprocess.run([*cmd,flag,'split','absent-name','published'],cwd=d,capture_output=True)
        assert result.returncode==1 and out.read_bytes()==b'sentinel',result.stderr
        assert b'absent' in result.stderr or b'no licensed' in result.stderr,result.stderr
        subprocess.run([*cmd,flag,'split','$ORIGIN','published'],cwd=d,check=True)
        assert out.read_bytes()==expected and out.stat().st_mode&0o777==0o751
        code='import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).value())'
        assert subprocess.check_output([sys.executable,'-c',code,out],env={'LC_ALL':'C'}).strip()==b'37'
        assert (d/'split').read_bytes()==src
        print(flag,'refusal retained sentinel; success changed only byte',at,'and the DSO returned 37')
