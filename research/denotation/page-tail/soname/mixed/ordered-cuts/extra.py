"""Run public and independently opened original/resource controls on a verified compiler prefix."""
import argparse, hashlib, json, os, runpy, struct, subprocess, sys, tempfile
from pathlib import Path
import tarfile

HERE=Path(__file__).resolve().parent
registered=runpy.run_path(str(HERE.parent/'replay.py'))
TEXT=registered['PATH']
def sha(b):return hashlib.sha256(b).hexdigest()

def run(lean,lib,rows,native=None):
    with tempfile.TemporaryDirectory(prefix='patchelf-row-context-') as tmp:
        d=Path(tmp)
        with tarfile.open(HERE.parent/'fixtures.tar.gz') as src:
            for name in registered['json'].loads((HERE.parent/'fixtures.json').read_text()):
                path=d/name;path.parent.mkdir(exist_ok=True)
                path.write_bytes(src.extractfile(name).read());path.chmod(0o755)
        runpy.run_path(str(HERE/'fixtures.py'))['make'](d)
        base=(d/'base').read_bytes()
        def variant(name, fn):
            original=bytearray(base);fn(original);(d/name).write_bytes(original)
        def word(b,off,tag,val):struct.pack_into('<QQ',b,off,tag,val)
        variant('absent',lambda b:word(b,0x1b8,24,0))
        variant('mixed',lambda b:word(b,0x1a8,29,b.index(b'_start\0')-0x138))
        variant('invalid-reference',lambda b:word(b,0x1b8,15,0x400000))
        variant('unterminated',lambda b:[word(b,off,24,0) for off in range(0x228,0x288,16)])
        def exposed(b,off):
            b[0xf0+24+4]=17
            struct.pack_into('<HQQ',b,0xf0+24+6,8,0x400000+off,1)
        variant('interior',lambda b:exposed(b,0x210))
        for src,tag in [('twice-tail',24),('twice-early',32)]:
            old=(d/'duplicate').read_bytes();b=bytearray(old)
            k=b.index(struct.pack('<4Q',16,0,15,29))
            word(b,k,15,29);word(b,k+16,16,29);exposed(b,k-16+tag);(d/src).write_bytes(b)
        (d/'counted').write_bytes(b'new\0hidden')
        tests=[('trailing','long',TEXT),('in-place','long',TEXT),('interior','long',TEXT),
               ('twice-early','long',TEXT),('twice-tail','long',TEXT),
               ('absent','empty',''),('absent','new',TEXT),('base','empty',''),('base','existing','_start'),
               ('base','short','ab'),('base','counted','@'+str(d/'counted')),('mixed','long',TEXT),
               ('mixed','short','q'),('mixed','identity','_start'),('mixed','forced',TEXT),
               ('invalid-reference','long',TEXT),('unterminated','long',TEXT)]
        result=[]
        for src,label,operand in tests:
            if rows and src not in rows:continue
            inp=d/src;before=inp.read_bytes();inp.chmod(0o755);out=d/'output'
            out.write_bytes(b'old');out.chmod(0o751)
            flags=(['--force-rpath'] if label=='forced' else [])+['--set-rpath',operand,'--output',str(out),str(inp)]
            env=os.environ if native else os.environ|{'LEAN_PATH':str(lib)}
            command=[native] if native else [lean,'--run',HERE.parent/'Run.lean']
            res=subprocess.run([*command,*flags],env=env,capture_output=True,timeout=90)
            data=out.read_bytes()
            info=dict(src=src,label=label,input=sha(before),status=res.returncode,stderr=res.stderr.decode().replace(str(d),'$WORK'))
            assert before==inp.read_bytes() and out.stat().st_mode&0o777==0o751
            if not res.returncode:
                info.update(bytes=len(data),sha=sha(data),linked=registered['linked_roles'](data))
                if src not in ['invalid-reference','unterminated']:
                    info['exec']=subprocess.run([out],timeout=10).returncode
                    w='_start' if src in ['trailing','in-place','interior','twice-early','twice-tail'] else 'sampled'
                    code='import ctypes,sys;s=ctypes.CDLL(sys.argv[1]);print(ctypes.c_ubyte.in_dll(s,sys.argv[2]).value,ctypes.c_ubyte.in_dll(s,"sampled").value)'
                    info['dlopen']=subprocess.check_output([sys.executable,'-IS','-c',code,out,w],timeout=10,text=True).strip()
            else:assert data==b'old'
            result.append(info)
        return result
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--native',type=Path);p.add_argument('lean',type=Path);p.add_argument('lib',type=Path);p.add_argument('cases',nargs='*');a=p.parse_args()
    print(json.dumps(run(a.lean,a.lib,a.cases,a.native),indent=2))
