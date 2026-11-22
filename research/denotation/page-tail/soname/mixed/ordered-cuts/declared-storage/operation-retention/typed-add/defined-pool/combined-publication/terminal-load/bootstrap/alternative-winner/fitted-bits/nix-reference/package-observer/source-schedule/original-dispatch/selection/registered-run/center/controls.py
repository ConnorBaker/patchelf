"""Observe the registered ELF SET, sentinel and actual glibc-mapped center bytes."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
parent = runpy.run_path(str(HERE.parent/'replay.py'))


def glibc_bytes(path, addresses):
    class LinkMap(ctypes.Structure):
        _fields_ = [('address', ctypes.c_size_t)]
    so = ctypes.CDLL(str(path))
    info = ctypes.CDLL(None).dlinfo
    info.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p]
    link = ctypes.POINTER(LinkMap)()
    assert info(so._handle, 2, ctypes.byref(link)) == 0
    return [ctypes.c_uint8.from_address(link.contents.address+n).value for n in addresses]


def controls(sdk, tiers, work):
    files = work/'files'
    two = parent['fixtures'](files)
    metadata = json.loads((parent['SCHEDULE'].parent/'installed-provider.json').read_bytes())['results']['original']
    libz = Path(metadata['registered'])/'libz.so.1'
    assert hashlib.sha256(libz.read_bytes()).hexdigest()==metadata['sha256']
    path = re.findall(r'\(RUNPATH\).*?\[(.*?)\]', subprocess.check_output(['readelf','-d',libz],text=True))[0]
    env=dict(os.environ,LEAN_PATH=str(tiers['checked']),PATH=str(sdk)+os.pathsep+os.environ['PATH'])
    parts=subprocess.check_output([sdk/'lean','-DwarningAsError=true','--run',HERE/'RawParts.lean',libz],env=env,text=True)
    assert parts.strip()=='(0, 63, true, some 0, false)'
    addresses = [0,1,30,31,32]
    actual = glibc_bytes(libz,addresses)
    assert actual==[127,69,0,0,64]
    cases = [(f'libz-repeat-{n}',libz,path,'@absent-key@',n,255, 'fallback') for n in addresses]
    cases.extend([('default-low',libz,path,'@absent-key@',0,255,'default'),
                  ('unmapped-window',two,'sampled','@absent-key@',31,255,'fallback'),
                  ('new-path',files/'plain.so',parent['WANTED'],parent['KEY'],461,0,'fallback')])
    def session(item):
        k,t = item
        env=dict(os.environ,LEAN_PATH=str(t),PATH=str(sdk)+os.pathsep+os.environ['PATH'])
        result={}
        for name,source,text,key,address,mask,mode in cases:
            args=[str(source),text,key,str(address),str(mask)]
            cmd = [sdk/'lean','-DwarningAsError=true','--run']
            probe = subprocess.check_output(cmd+[HERE/'Probe.lean',*args],env=env,cwd=t,text=True).strip()
            out=work/(k+name);out.write_bytes(b'KEEP')
            p=subprocess.run(cmd+[t/'Run.lean',mode,source,out,*args[1:]],cwd=t,env=env,capture_output=True,text=True)
            b=out.read_bytes()
            result[name]={'readContextStoredOnlyChoice':probe,'status':p.returncode,'stderr':p.stderr.strip(),
                          'sha256':hashlib.sha256(b).hexdigest(),'size':len(b),'identity':b==source.read_bytes(),
                          'sentinel':b==b'KEEP'}
        return k,result
    with ThreadPoolExecutor(max_workers=3) as pool:
        outcomes=dict(pool.map(session,tiers.items()))
    return {'originalLibz':metadata['sha256'],'originalRunpath':path,
            'glibcRead':dict(zip(map(str,addresses),actual)),'cases':outcomes}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ['sdk','prior','checked','boundary']:p.add_argument(arg,type=Path)
    p.add_argument('--report',type=Path)
    args=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='checked-center-') as w:
        result=controls(args.sdk.resolve(),{k:getattr(args,k).resolve() for k in ['prior','checked','boundary']},Path(w))
    if args.report:args.report.write_text(json.dumps(result,indent=2)+'\n')
    else:assert result==json.loads((HERE/'controls.json').read_bytes())
    print('24 registered/default invocations and 24 direct observation/admission probes passed')
