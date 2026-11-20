"""Recreate the mixed C output used by the maintained mode_only.py discriminator."""
import argparse, hashlib, json, os, shutil, struct, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory
ap=argparse.ArgumentParser()
for key in ['source','providers','alternate','reference','editor','lean','imports','cli-imports']:
    ap.add_argument('--'+key, type=Path, required=True)
a=ap.parse_args()
def digest(b): return hashlib.sha256(b).hexdigest()
def call(cmd, env=None):
    p=subprocess.run(cmd,env=env,capture_output=True,text=True,check=True)
    return p.stdout.strip(),p.stderr.strip()
def observe(f, alternate):
    b=f.read_bytes()
    tags=[struct.unpack_from('<Q',b,at)[0] for at in [0x20010,0x30010]]
    expr='import ctypes,sys;d=ctypes.CDLL(sys.argv[1]);print(d.answer(),d.second_need())'
    values,_=call([sys.executable,'-c',expr,f], dict(os.environ,LD_LIBRARY_PATH=str(alternate)))
    return dict(tags=tags,guest=values,digest=digest(b))
base=dict(os.environ)
base.pop('PATCHELF_DEBUG',None)
raw=bytearray(a.source.read_bytes())
assert digest(raw)=='55444970cf04f83865aeec71fbc237ca0879b2bed9b7bbc9108ad47d6de429f3'
request='$ORIGIN/providers'
assert raw[2629:2647]==request.encode()+b':'
raw[2646]=0
r={'editor':digest(a.editor.read_bytes()),'reference':digest(a.reference.read_bytes()),'cases':[]}
with TemporaryDirectory() as tmp:
    d=Path(tmp)
    shutil.copytree(a.providers,d/'providers')
    source=d/'original.so';src=d/'mixed.so';source.write_bytes(raw)
    call([a.reference,'--force-rpath','--set-rpath',request,'--output',src,source],base)
    r['mixed']=observe(src,a.alternate)
    assert r['mixed']['tags']==[15,29] and r['mixed']['guest']=='71 99' and r['mixed']['digest']=='5dcdc330bf399f0fe36b8076d4843a9563fbda3544c523c30aa89f42b1926f46'
    for force in [False,True]:
        expected=None
        for mode in ['quiet','env','explicit']:
            env=base|({'PATCHELF_DEBUG':'1'} if mode=='env' else {})
            dst=d/'out.so'
            cmd=[a.editor]+(['--debug'] if mode=='explicit' else [])+(['--force-rpath'] if force else [])+['--set-rpath',request,'--output',dst,src]
            _,err=call(cmd,env)
            obs=observe(dst,a.alternate)
            assert obs['tags']==([15,15] if force else [29,29])
            assert obs['guest']==('35 99' if force else '71 99')
            assert expected in (None,obs['digest'])
            expected=obs['digest']
            diagnostic='using class-indexed DYNAMIC path realization' in err
            assert diagnostic==(force and mode!='quiet')
            r['cases'].append(dict(force=force,mode=mode,stderr=err.replace(str(src),'mixed.so'),**obs))
    r['preferred'],_=call([a.lean,'-j1','-DwarningAsError=true','--run',Path(__file__).with_name('Preferred.lean'),src],
                            base|{'LEAN_PATH':os.pathsep.join(map(str,[a.imports,a.cli_imports]))})
    assert r['preferred'].splitlines()==['(false, true, false, Except.ok ())','(true, true, true, Except.error "requested path or retained symbol/string meaning changed")']
print(json.dumps(r,indent=2))
