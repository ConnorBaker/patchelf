"""Compare independent package observations and actual diagnostic streams from a single executable."""
from pathlib import Path
import argparse, hashlib, json, os, runpy, subprocess, sys, tempfile
HERE=Path(__file__).resolve().parent
REPO=next(p for p in HERE.parents if (p/'.git').exists())
GEN=REPO/'research/denotation/shared-index-choice/reached/replay.py'
def sha(data):return hashlib.sha256(data).hexdigest()
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('name')
    parser.add_argument('receipt',type=Path)
    parser.add_argument('command',nargs='+')
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='add-trace-matrix-') as tmp:
        w=Path(tmp);sources=list(runpy.run_path(str(GEN))['sources'](w))
        base=['--add-rpath','x'];pr='--print-rpath';fr='--force-rpath';db='--debug'
        requests={'bare':(base,None),'environment':(base,'1'),'empty-environment':(base,''),
          'debug-before':([db,*base],None),'debug-after':([*base,db],None),'debug-twice':([db,*base,db],None),
          'print-before':([pr,*base],None),'print-after':([*base,pr],None),
          'print-environment':([pr,*base],'1'),'print-debug':([db,*base,pr],None),
          'force':([fr,*base],None),'force-environment':([*base,fr],'1'),'force-debug':([db,fr,*base],None)}
        env={k:v for k,v in os.environ.items() if k not in ['PATCHELF_DEBUG','LD_PRELOAD','LD_LIBRARY_PATH','LD_AUDIT']}
        results={}
        for kind,entry,hide,src in sources:
            if entry or hide:continue
            dst=w/'result.so'
            before=src.read_bytes()
            rows={}
            for name,(options,debug) in requests.items():
                dst.write_bytes(b'sentinel');dst.chmod(0o640);mtime=dst.stat().st_mtime_ns
                c=subprocess.run([*args.command,*options,'--output',dst,src],capture_output=True,env=env if debug is None else env|{'PATCHELF_DEBUG':debug})
                out=dst.read_bytes()
                assert src.read_bytes()==before
                v={'status':c.returncode,'stdout':c.stdout.decode().replace(tmp,'$WORK'),'stderr':c.stderr.decode().replace(tmp,'$WORK'),'sha':sha(out),'mode':oct(dst.stat().st_mode & 0o7777)}
                if not c.returncode:
                    p=subprocess.run([sys.executable,'-IS','-c','import ctypes as c,sys;l=c.CDLL(sys.argv[1]);print(l.value(),c.c_ubyte.in_dll(l,"watch").value)',dst],capture_output=True,check=True,env=env)
                    v['guest']=p.stdout.decode().strip()
                    v['field']=out[65256:65264].hex()
                    observed=subprocess.run(['readelf','-dW',dst],capture_output=True,text=True,check=True,env=env)
                    v['path_rows']=[l.split('(',1)[1].split(')',1)[0] for l in observed.stdout.splitlines() if '(RPATH)' in l or '(RUNPATH)' in l]
                else:
                    assert out==b'sentinel' and dst.stat().st_mtime_ns==mtime and v['mode']=='0o640',(name,v)
                rows[name]=v
            results[kind]={'source':sha(before),'values':rows}
    args.receipt.write_text(json.dumps(dict(editor=args.name,results=results),indent=2)+'\n')
if __name__=='__main__':main()
