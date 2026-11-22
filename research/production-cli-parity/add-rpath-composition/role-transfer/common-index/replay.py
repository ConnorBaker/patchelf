"""Replay the ordinary and per-role stored-index alternatives on the same GNU inputs."""
import argparse
import gzip
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import importlib.util
import json
import os
import shutil
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode=True
spec=importlib.util.spec_from_file_location("base", HERE.parent/"replay.py")
base=importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)

def generate(w):
    w.mkdir()
    original=base.sp.run
    target=b'$ORIGIN:x'
    def link(args,**kw):
        if 'client.c' in args: args=[*args,'-Wl,-soname,$ORIGIN:x!unused!$ORIGIN:x!abcdefghij']
        return original(args,**kw)
    with patch.object(base.fixture.subprocess,'run',link): base.fixture.generate(w)
    b=bytearray((w/'path').read_bytes())
    sh=base.fixture.sections(b)
    ns=sh['.dynstr'][2];ls=sh['.linked_names'][2]
    for s in [ns,ls]:
        p=b.find(b'$ORIGIN:x!unused!$ORIGIN:x!abcdefghij\0',s[4],s[4]+s[5]);assert p>=0
        b[p+len(target)]=0
        spare=p+len(target)+len(b'!unused!')-s[4]
        b[s[4]+spare+len(target)] = 0
    b[ls[4]+spare+10:ls[4]+spare+20] = b'$XRIGIN:x\0'
    (w/'missing').write_bytes(b)
    b[ls[4]+spare+1]=ord('X')
    (w/'aligned').write_bytes(b)


def run(w, sdk, lib, selected, upstream):
    assert base.sha(selected.read_bytes())==base.EDITORS["selected"]
    assert base.sha(upstream.read_bytes())==base.EDITORS["upstream"]
    for name,expected in json.loads((HERE/"interfaces.json").read_bytes()).items():
        assert base.sha((lib/(name.replace(".","/")+".olean")).read_bytes())==expected,name
    shutil.copyfile(HERE/"Index.lean",w/"Index.lean")
    (w/"Run.lean").write_text("import Patchelf.CLI.Flags\ndef main (args : List String) : IO UInt32 := Patchelf.CLI.runFlags args (process := true)\n")
    d=w/"pair"
    generate(d)
    res={}

    env={k:v for k,v in os.environ.items() if k not in ['LD_PRELOAD','LD_LIBRARY_PATH','LD_AUDIT']}
    env.update(LEAN_PATH=str(lib), PATH=str(sdk)+os.pathsep+env['PATH'])
    subprocess.run([sdk/'lean','-DwarningAsError=true','-o',w/'Index.olean',w/'Index.lean'],env=env,cwd=w,check=True)
    subprocess.run([sdk/'leanchecker','Index'],env=env|{'LEAN_PATH':str(w)+os.pathsep+str(lib)},cwd=w,check=True)
    def guest(p):
        r=subprocess.run([sys.executable,'-c','import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).value())',p],cwd=w,env=env,capture_output=True,text=True)
        return r.stdout.strip() if not r.returncode else r.stderr.strip().splitlines()[-1]
    def row(p):
        return dict(sha=base.sha(p.read_bytes()),roles=base.observe(p),guest=guest(p),length=p.stat().st_size)
    for n in ['missing','aligned']:
        src=d/n
        data=src.read_bytes();sh=base.fixture.sections(data)
        codes={}
        for title,pool,text in [('linked','.linked_names',b'$XRIGIN:x'),('runtime','.dynstr',b'$ORIGIN:x')]:
            s=sh[pool][2];b=data[s[4]:s[4]+s[5]]
            codes[title]=[i for i in range(len(b)) if b.startswith(text+b'\0',i)]
        assert codes=={'linked':([54] if n=='missing' else [44,54]),'runtime':[27,44]}
        res[n]={'source':row(src),'stored':codes}
        for kind,exe in [('92d',[selected]),('f64a',['lean','--run',w/'Run.lean']),('cpp',[upstream]),('role',['lean','--run',w/'Index.lean'])]:
            for action in ['add','set'] if kind!='role' else ['per-role']:
                out=d/(n+kind+action);out.write_bytes(b'untouched')
                flags=['--'+action+'-rpath',('x' if action=='add' else '$ORIGIN:x'),'--output',out,src] if kind!='role' else [src,out]
                r=subprocess.run([*exe,*flags],env=env,capture_output=True,text=True);entry={'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr}
                if r.returncode:
                    assert out.read_bytes()==b'untouched'
                else:
                    entry.update(row(out))
                    assert entry['guest']=='37'
                    assert subprocess.run([selected,'validate',out],capture_output=True).returncode==0
                res[n][kind+'-'+action]=entry
        for kind in ['92d','f64a']:
            assert res[n][kind+'-add']['exit']==1 and res[n][kind+'-set']['exit']==0
        assert res[n]['cpp-add']['sha']==res[n]['cpp-set']['sha']
        assert res[n]['role-per-role']['exit']==(1 if n=='missing' else 0)
        assert subprocess.run([selected,'validate',src],capture_output=True).returncode==0
        assert data==src.read_bytes()
    d.rename(w/'relocated')
    d=w/'relocated'
    p=d/'alignedroleper-role'
    assert guest(p)=='37'
    (d/'libpkgdep.so').rename(d/'withdrawn')
    assert all('libpkgdep.so' in guest(f) for f in [d/'aligned',p,d/'alignedf64aset',d/'alignedcppadd'])
    assert [(i,a,b) for i,(a,b) in enumerate(zip((d/'missing').read_bytes(),(d/'aligned').read_bytes())) if a!=b]==[(65634,79,88)]
    assert [(i,a,b) for i,(a,b) in enumerate(zip((d/'aligned').read_bytes(),p.read_bytes())) if a!=b]==[(65256,65,44)]
    res['relocatedProvider']={'withSibling':37,'afterWithdraw':'libpkgdep.so missing'}
    return res

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for name in ("sdk","lib","selected","upstream"): ap.add_argument(name,type=Path)
    a=ap.parse_args()
    with TemporaryDirectory(prefix="path-role-index-") as temp:
        res=run(Path(temp),*[getattr(a,k).resolve() for k in ("sdk","lib","selected","upstream")])
        assert json.loads(json.dumps(res))==json.load(gzip.open(HERE/"results.json.gz"))
        print("Per-role index 44 verified on all 11 fresh roles; disjoint index sets refused. Fourteen command and direct outcomes matched.")
