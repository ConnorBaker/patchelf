"""Exercise the shared DYNAMIC reader and prefix writer through real file actions."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import ctypes

editor, previous, candidate, work = map(Path, sys.argv[1:])
sys.path.insert(0, str(editor / 'tests'))
from nodeflib_formats import words
work.mkdir()
def run(args):
    return subprocess.run(args, capture_output=True, check=True).stdout
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
observations = {}
for abi, order, emulation in [('ilp32','EL','32'), ('ilp32','EB','32b'), ('lp64','EL',''), ('lp64','EB','b')]:
    case = work / (abi + order)
    case.mkdir()
    asm = case/'lib.s'
    asm.write_text('.section .interp,"a"\n.asciz "/ld.so"\n.text\n.global payload\n.type payload,%function\npayload: mov w0, #37\nret\n')
    obj, dep, src = case/'lib.o', case/'dep.so', case/'source.so'
    run(['aarch64-linux-gnu-as','-mabi='+abi,'-'+order,'-o',obj,asm])
    ld = ['aarch64-linux-gnu-ld','-m','aarch64linux'+emulation,'-shared']
    run([*ld,'-soname','librows.so','-o',dep,obj])
    run([*ld,'-soname','libsource.so','-rpath','$ORIGIN','--no-as-needed',dep,obj,'-o',src])
    records, width, endian = words(src.read_bytes())
    assert not any(t==21 for t,_,_ in records)
    stages = []
    for flags in ([], ['--print-needed','--print-rpath']):
        for exe, dst in [(previous,case/'stock.so'),(candidate,case/'candidate.so')]:
            stdout = run([exe,*flags,'--add-debug-tag','--output',dst,src])
            assert stdout == (b'$ORIGIN\nlibrows.so\n' if flags else b'')
            fresh,_,_ = words(dst.read_bytes())
            assert [r[:2] for r in fresh] == [(21,0)] + [r[:2] for r in records]
            assert run([exe,'--print-needed','--print-rpath',dst]) == b'$ORIGIN\nlibrows.so\n'
        assert (case/'candidate.so').read_bytes()==(case/'stock.so').read_bytes()
        stages.append(digest(case/'candidate.so'))
    assert stages[0] == stages[1]
    if abi+order=='lp64EL':
        os.symlink('dep.so',case/'librows.so')
        for path in [src,case/'stock.so',case/'candidate.so']:
            assert ctypes.CDLL(str(path.resolve())).payload()==37
    observations[abi+order] = [len(records),width,endian,digest(src),stages[0]]
print(json.dumps(observations,indent=2))
