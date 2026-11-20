"""Reopen both installed originals and compare qualifiedRun's bytes to normal process=true output."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import subprocess

inputs = {
    'cli': ('/nix/store/ps20z0si9yp6zyk8101hp6mvhz2zfmip-nix-pgo-2.36.0pre20261113_602cd88/bin/nix',
            'cli published with spaces/nix','099b6b11e5063e0dedf60106a73ce6267634182cbf6b41d888d660c07f4adb1d',
            'c36837d1324ee97990091d801d159e5ca04991f9dd750273af7f709ed1085d32',
            '095569833aedc36ec7618f3d009738fecb8468355f41574f65086b219ab730a4',8288104),
    'lib': ('/nix/store/llaxmad0fxwg9a2izaw7bid76lnrnqcl-nix-store-pgo-2.36.0pre/lib/libnixstore.so.2.36.0',
            'lib published with spaces/libnixstore.so.2.36.0','e27c051675a415c142ea2fe83153350691d41c45a8dd17a8663da5b44341e690',
            '80a2e3a0e3685f3c699302260f7baf87d91af574e8dbb4cea106c4b699dd7374',
            '65c1a17cbd2b32b83dfa6e5f80db8714164cdad1f3020aec2930dae48835dbe0',10939616)}
exe_sha = '76c10cf5219a1c637aa82ff7b430f189650d4949c71b882e60269f628d86167e'

def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()

parser = argparse.ArgumentParser(description=__doc__)
for key in ('exe','sdk','product','out'):
    parser.add_argument('--'+key,type=Path,required=True)
parser.add_argument('--proof-dir',type=Path,action='append',required=True,
                    help='Compiled research root, repeat in import search order if necessary')
a = parser.parse_args()
packet = Path(__file__).resolve().parent
requests = packet.parent.parent/'fit-mapped-names/controls'
out = a.out.resolve()
out.mkdir(parents=True,exist_ok=False)
env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[*[p.resolve() for p in a.proof_dir],
    a.product.resolve()/'.lake/build/lib/lean',a.product.resolve()/'.lake/packages/Cli/.lake/build/lib/lean'])))
exe = a.exe.resolve()
assert digest(exe)==exe_sha
def run(key):
    name,dest,original,request,published,size=inputs[key]
    src=Path(name)
    req=requests/(key+'.request')
    assert digest(src)==original and digest(req)==request
    (out/dest).parent.mkdir()
    argv=[str(exe),'--set-rpath',req.read_bytes().decode(),'--output',dest,name]
    cmd=subprocess.run(argv,cwd=out,capture_output=True,check=True)
    assert digest(out/dest)==published and digest(src)==original
    acquired=subprocess.check_output([a.sdk.resolve()/'bin/lean','-j1','-DwarningAsError=true','--run',
        packet/'InspectQualified.lean',name,dest,req,out/dest],cwd=out,env=env,text=True).strip()
    assert acquired==f'admitted=true words=1 bytes={size} changed=true normal=true',acquired
    return key, dict(source=original,request=request,output=published,size=size,destination=dest,
                     qualifier=acquired,normalExit=cmd.returncode,normalStderr=cmd.stderr.decode())
with concurrent.futures.ThreadPoolExecutor(2) as pool:
    results=dict(pool.map(run,inputs))
report=dict(executable=exe_sha,results=results)
(out/'result.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
if (packet/'expected.json').exists():
    assert json.loads((packet/'expected.json').read_bytes())==report
