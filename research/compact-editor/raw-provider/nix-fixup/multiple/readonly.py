"""Run the same hook on read-only copies with providers present."""
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys

stage=Path(sys.argv[1]).resolve()
frozen=stage/'unwritable'
frozen.mkdir()
rows=(stage/'inventory/cases').read_text().splitlines()
tool=stage/'pack/RUNPATH-lean-tools'
assert os.geteuid()!=0
for i,line in enumerate(rows):
    source,dest=map(Path,line.split('\t'))
    package=frozen/str(i)
    package.mkdir()
    copy=package/'engine.so'
    shutil.copyfile(source,copy)
    os.utime(copy,(1000000000,1000000000))
    copy.chmod(0o444)
    try:
        fd=os.open(copy,os.O_WRONLY)
    except PermissionError:
        pass
    else:
        os.close(fd)
        raise AssertionError('expected an unwritable input')
    trace=frozen/f'{i}.syscalls'
    log=frozen/f'{i}.args'
    pro=sp.run(['strace','-f','-qq','-s','400','-e','trace=%file','-o',trace,
                'bash','-c','source "$1/predicate.sh"; source "$1/hook.sh"; prefix="$2"; eval "${fixupOutputHooks[0]}"',
                'sh',stage,package],capture_output=True,text=True,
               env=dict(os.environ,PATH=str(tool)+':'+os.environ['PATH'],TRACE=str(log),PATCH=str(stage/'editor/.lake/build/bin/patchelf')))
    args=log.read_text().splitlines()
    assert args[:2]==['--shrink-rpath',str(copy)] and pro.returncode==0
    wants_write=dest.read_bytes()!=source.read_bytes()
    writes=[t for t in trace.read_text().splitlines() if f'"{copy}"' in t and 'O_WRONLY' in t]
    assert int(args[-1].split()[-1])==int(wants_write)
    assert (len(writes)==1 and 'EACCES' in writes[0]) if wants_write else not writes
    assert copy.read_bytes()==source.read_bytes() and copy.stat().st_mtime==1000000000
    print(i,'write needed' if wants_write else 'unmodified','editor',int(wants_write),'hook',pro.returncode,'published',False)
