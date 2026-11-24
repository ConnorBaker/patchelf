"""Distinguish opening a map from encountering a read error on an already opened stream."""
from pathlib import Path
import os, sys, tempfile
from streams import run
with tempfile.TemporaryDirectory() as tmp:
    work=Path(tmp)
    raw=work/os.fsdecode(b'raw-\xff')
    for label,tool in zip(['upstream','previous','byte','getline','ifstream'],sys.argv[1:],strict=True):
        for case in ('missing','denied','directory','read-error'):
            operand=raw
            if case=='denied':
                raw.write_bytes(b'old new\n')
                raw.chmod(0)
            elif case=='directory': raw.mkdir()
            elif case=='read-error': operand='/proc/self/mem'
            result=run(Path(tool).resolve(),'--rename-dynamic-symbols',operand,'--version')
            message=result.stderr.replace(os.fsencode(work),b'WORK')
            if case=='missing' or case=='denied':
                assert result.returncode==1 and result.stdout==b''
                suffix=b'No such file or directory' if case=='missing' else b'Permission denied'
                assert message==b'patchelf: Cannot open map file WORK/raw-\xff: '+suffix+b'\n'
            elif case=='directory' or label!='previous':
                assert result.returncode==0 and not result.stderr
            else:
                assert result.returncode and b'5' in result.stderr
            if case=='denied': raw.unlink()
            if case=='directory': raw.rmdir()
            print(label,case,result.returncode,repr(message))
