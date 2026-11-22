"""Recreate the 17 original-input classification probes after reconstructing the bound proof tier."""
import argparse,hashlib,json,os,runpy,struct,subprocess,sys,tarfile,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
BASE=HERE.parent/'prepared'
sys.path.insert(0,str(BASE))
SHA=lambda x:hashlib.sha256(x).hexdigest()
def run_cases(sdk,up,env,work):
    with tarfile.open(HERE.parents[2]/'fixtures.tar.gz') as tar:original=tar.extractfile('base').read()
    for case in json.loads((HERE/'controls.json').read_bytes()):
        n={'original':1,'word':8,'width9':9,'width16':16,'width17':17}[case['size']]
        src=bytearray(original)
        src[0xf0+24+4]=17
        struct.pack_into('<HQQ',src,0xf0+24+6,8,0x400210,n)
        assert SHA(src)==case['source']
        inp=work/'source';out=work/'output';inp.write_bytes(src);out.unlink(missing_ok=True)
        proc=subprocess.run([sdk/'lean','--run','PreparedCase.lean',inp,case['operand'],out],
                            cwd=up,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        assert (proc.returncode,proc.stdout.strip())==(case['status'],case['report']),(case,proc.stdout)
        assert (SHA(out.read_bytes()) if out.exists() else None)==case['out'],case
        assert inp.read_bytes()==src
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('sdk',type=Path);parser.add_argument('donor',type=Path)
    a=parser.parse_args();spec=runpy.run_path(str(BASE/'replay.py'));sdk=a.sdk.resolve()
    with tempfile.TemporaryDirectory(prefix='runpath-widths-') as t:
        w=Path(t);up,env=spec['build'](sdk,a.donor.resolve(),HERE,w)
        run_cases(sdk,up,env,w)
