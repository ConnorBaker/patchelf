"""Exercise the actual public parser, publisher, original bytes and fresh readers."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
for name in ['prefix','lean','installed','selected','result']:
    parser.add_argument(name,type=Path)
parser.add_argument('--small',type=Path,help='Directory containing plain4096.so and moved4096.so')
args=parser.parse_args()
def sha(data): return hashlib.sha256(data).hexdigest()
def call(argv, **kw):
    proc=subprocess.run(list(map(str, argv)),capture_output=True,**kw)
    return dict(code=proc.returncode,out=proc.stdout.decode(),err=proc.stderr.decode())
loose_hash='ce48efa3ba0fea75d5a40a651626046edcc99cc20b8f23d0daddbad103ee6885'
request='$ORIGIN/../lib'
with tempfile.TemporaryDirectory(prefix='patchelf-normal-placement-') as tmp:
    work=Path(tmp);editor=args.selected.resolve()
    if editor.suffix=='.zst':
        binary=work/'selected'
        with binary.open('wb') as f:
            subprocess.run(['zstd','-qdc',editor],stdout=f,check=True)
        binary.chmod(0o755);editor=binary
    assert sha(editor.read_bytes())=='5a55eeee92ded6f165c7e4ee74a17791fd50ed72b5aa29359b654f2f306a5342'
    source=args.installed.read_bytes()
    assert sha(source)=='e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f'
    assert struct.unpack_from('<QQ',source,0xff480)==(0x6ffffff0,0xad4e)
    loose=bytearray(source);struct.pack_into('<QQ',loose,0xff480,0x6ffffff0,0xf0068)
    assert sha(loose)==loose_hash
    tight=bytearray(loose);tight[999555]=0xa5
    blocked=bytearray(loose);blocked[999554]=0xa5
    inputs=dict(installed=source,loose=loose,tight=tight,blocked=blocked)
    if args.small:
        for n in ('plain','moved'):
            inputs[n]=(args.small/(n+'4096.so')).read_bytes()
    def run_case(item):
        name,b=item; src=work/(name+'.so');src.write_bytes(b)
        a=work/(name+'.selected');c=work/(name+'.candidate')
        selected=call([editor,'--force-rpath','--set-rpath',request,'--output',a,src])
        cmd=[args.lean,'-DwarningAsError=true','--run',here/'Public.lean','--force-rpath',
             '--set-rpath',request,'--output',c,src]
        candidate=call(cmd,env=dict(os.environ,LEAN_PATH=str(args.prefix.resolve())))
        assert src.read_bytes()==b
        result=dict(source=sha(b),selected=selected,candidate=candidate,
                    selected_sha=sha(a.read_bytes()) if a.exists() else None,
                    candidate_sha=sha(c.read_bytes()) if c.exists() else None)
        if name in ('installed','plain'):
            assert selected['code']==0 and a.read_bytes()==c.read_bytes()
        else: assert selected['code']!=0 and not a.exists()
        if name=='blocked':
            assert candidate['code']!=0 and not c.exists()
            return name,result
        assert candidate['code']==0 and c.exists()
        result['actual_print']=call([editor,'--print-rpath',c])
        result['validate']=call([editor,'validate',c])
        assert result['validate']['code']==0 and result['actual_print']['out']==request+'\n'
        if name in ('plain','moved'):
            result['load']=call([sys.executable,'-c',
                'import ctypes,os,resource,sys;resource.setrlimit(resource.RLIMIT_CORE,(0,0));print(ctypes.CDLL(sys.argv[1],mode=os.RTLD_NOW).probe())',c])
            assert result['load']['out']=='42\n'
        else:
            result['load']=call([sys.executable,here/'native.py',c])
        assert result['load']['code']==0
        return name,result
    with ThreadPoolExecutor(max_workers=4) as pool:
        results=dict(pool.map(run_case, inputs.items()))
    args.result.write_text(json.dumps(results,indent=2,sort_keys=True)+'\n')
