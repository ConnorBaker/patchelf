"""Discriminate storage after the elected string pool with declared and live readers."""
from pathlib import Path
import hashlib
import os
import runpy
import struct
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
prior=runpy.run_path(str(HERE.parent/'check.py'))
elf,embed,run,observe,compile_inputs=(prior[k] for k in ('elf','embed','run','observe','compile_inputs'))
ADD=['--add-needed','libfoo.so']


def watched(src,out,at,section=False):
    b=bytearray(src.read_bytes())
    ps,ss,ns=elf(b)
    dyn=ns['.dynamic'][1]
    _,st=ss[dyn[6]]
    va=st[3]+st[5]+at
    for _,s in ss:
        if s[1] not in (2,11): continue
        for pos in range(s[4],s[4]+s[5],s[9]):
            name=ss[s[6]][1][4]+struct.unpack_from('<I',b,pos)[0]
            if b.startswith(b'watch\0',name): struct.pack_into('<HQQ',b,pos+6,dyn[6],va,1)
    if section:
        i,r=ns['.comment']
        struct.pack_into('<QQ',b,i+24,st[4]+st[5]+at,1)
    out.write_bytes(b)
    return st[4]+st[5]+at


def check(d,base,common,inside,cpp):
    env=dict(os.environ,LD_LIBRARY_PATH=str(d))
    probe=compile_inputs(d)
    (d/'watch.c').write_text('__attribute__((section(".adjacent_data"))) const unsigned char watch=0;\n')
    watched_src=d/'with-watch.so'
    subprocess.run(['cc','-g','-O2','-nostdlib','-shared','-fPIC','-Wl,-Tpht-collision.ld',
                    'pht-collision.c','watch.c','-o',watched_src],cwd=d,check=True)
    original=d/'original.so'; embed(d/'raw.so',original)
    built=d/'watched.so'; embed(watched_src,built)
    for case,i,section in [('official',None,False),('changed',0,False),('equal',9,False),('section',9,True)]:
        src=original
        if i is not None:
            src=d/(case+'.so'); pos=watched(built,src,i,section)
        before=observe(env,probe,src)
        for label,tool in [('common',common),('inside',inside),('C++',cpp)]:
            out=d/'output.so'
            a=run(tool,ADD,src,out); assert not a.returncode,(case,label,a.stderr)
            bare=out.read_bytes(); final=observe(env,probe,out)
            assert final[:4]==before[:4] and final[4]=='23',(case,label,final,before)
            b=run(tool,['--print-needed',*ADD],src,out)
            assert b.returncode==0 and bare==out.read_bytes()
            assert subprocess.check_output([tool,'--print-needed',out])==b'libfoo.so\n'
            old=elf(src.read_bytes())[2]['.dynstr'][1]; new=elf(bare)[2]['.dynstr'][1]
            kept=final[5]==before[5]
            if label!='C++':
                assert kept==(label=='inside' and case in ('official','equal')), (case,label,final[5],before[5])
                assert (old[3:5]==new[3:5])==kept
            if i is not None:
                raw=subprocess.check_output([sys.executable,'-c',"import ctypes,sys;print(ctypes.c_ubyte.in_dll(ctypes.CDLL(sys.argv[1]),'watch').value)",out],env=env,text=True)
                assert raw.strip()=='0' and bare[pos]==0,(case,label,raw,bare[pos])
            if kept:
                ps0=elf(src.read_bytes())[0]; ps1=elf(bare)[0]
                assert ps0==ps1
            print(case,label,'pool file/VA unchanged',old[3:5]==new[3:5],final[5],'old buffer/neighbor unchanged, provider 23')
    absent=d/'withdrawn'
    (d/'libfoo.so').rename(absent)
    q=subprocess.run([probe,out],capture_output=True,env=env)
    assert q.returncode and b'libfoo.so' in q.stderr
    print('withdrawal of requested provider prevents actual loading')
if __name__=='__main__':
    tools=[Path(s).resolve() for s in sys.argv[1:]]
    print('SHA-256',*[hashlib.sha256(x.read_bytes()).hexdigest() for x in tools])
    with tempfile.TemporaryDirectory() as td: check(Path(td),*tools)
