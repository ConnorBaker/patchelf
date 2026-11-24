#!/usr/bin/python3
import hashlib,json,os
from pathlib import Path
import subprocess,sys
root=Path(__file__).resolve().parent
path=Path(sys.argv[-1])
src=path.read_bytes()
mode=path.stat().st_mode
results=[]
tools = os.getenv('PATCHELF_SPLIT_TOOLS')
tools = [Path(p) for p in tools.split(os.pathsep)] if tools else [
    root/tier/'.lake/build/bin/patchelf' for tier in ['original','splitter','newer-scan','newer-split']]
for tool in tools:
    if results:
        path.write_bytes(src)
        path.chmod(mode)
    p=subprocess.run([tool,*sys.argv[1:]],capture_output=True)
    results.append((p.returncode,p.stdout,p.stderr,path.read_bytes(),path.stat().st_mode))
if len(results) < 2 or results.count(results[0]) != len(tools):
    with Path('mismatched.jsonl').open('a') as f:
        print(json.dumps(sys.argv[1:]),file=f)
    raise RuntimeError(f'Ordinary commands disagree on {sys.argv[1:]}')
status,out,err,new,mode=results[0]
with (Path.cwd()/'matched.jsonl').open('a') as f:
    print(json.dumps([sys.argv[1],hashlib.sha256(src).hexdigest(),status,hashlib.sha256(new).hexdigest()]),file=f)
sys.stdout.buffer.write(out)
sys.stderr.buffer.write(err)
sys.exit(status)
