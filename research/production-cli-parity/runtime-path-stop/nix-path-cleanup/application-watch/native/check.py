"""Inspect existing files independently of their producer. Print paths, native calls and Nix scan."""
import argparse,hashlib,json,os,subprocess,sys
from pathlib import Path
store='wqgd8pbgnxrvjqhrywaqfvm0n4l08kp7-nix-pgo-2.36.0pre20261113_602cd88-with-tarmac'
def sha(f):return hashlib.sha256(Path(f).read_bytes()).hexdigest()
def check(f,scanner,editor,extra=()):
    f=Path(f).resolve();before=sha(f); native={}
    env={k:v for k,v in os.environ.items() if k not in ('LD_AUDIT','LD_PRELOAD','LD_BIND_NOW','LD_LIBRARY_PATH')}
    for mode in ('lazy','now'):
        native[mode]=json.loads(subprocess.check_output([sys.executable,Path(__file__).with_name('native.py'),mode,f,*[f'{v},{n}' for v,n in extra]],env=env))
    assert native['lazy']==native['now']
    refs=subprocess.check_output([scanner,f,store],env=env,text=True).splitlines()
    assert refs in ([],[store])
    raw=subprocess.check_output([editor,'--print-rpath',f],env=env)
    assert sha(f)==before
    return dict(sha256=before,native=native,printed_hex=raw.hex(),found=refs)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('scanner',type=Path);p.add_argument('editor',type=Path);p.add_argument('files',nargs='+',type=Path)
    a=p.parse_args()
    print(json.dumps({str(f):check(f,a.scanner,a.editor) for f in a.files},indent=2))
