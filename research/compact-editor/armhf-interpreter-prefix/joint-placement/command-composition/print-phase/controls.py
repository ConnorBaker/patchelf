"""Reproduce optional-print order on real files and verify that the input and destination have the expected bytes."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
PIN='10298194e63749b5b5d197b87b43b1e38c26295b'

def run(binary,work):
    raw=subprocess.check_output(['git','-C',HERE,'show',f'{PIN}:tests/no-rpath-prebuild/no-rpath-armhf'])
    assert raw.count(b'.interp\0')==1
    absent=raw.replace(b'.interp\0',b'.xnterp\0')
    abuse=['--page-size','4096','--set-interpreter','/'+'x'*4096,'--set-rpath','/example','--print-rpath','--print-needed']
    abi=['--print-os-abi','--set-os-abi','Linux']
    normal=raw[:7]+b'\x03'+raw[8:]
    changed=absent[:7]+b'\x03'+absent[8:]
    old='/lib/ld-linux-armhf.so.3\n'
    records=[]
    for case,data,args,pairs in [
            ('query-error',absent,abi,[(0,'System V\n','',changed),(1,'',"cannot find section '.interp'",b'sentinel')]),
            ('later-error',raw,abuse,[(1,'','unsupported interpreter resize',b'sentinel'),
                                     (1,old,'unsupported interpreter resize',b'sentinel')]),
            ('normal-write',raw,abi,[(0,'System V\n','',normal),(0,old+'System V\n','',normal)])]:
        for printed,(code,output,error,dest) in enumerate(pairs):
            f=work/'input'; out=work/'out'
            f.write_bytes(data); out.write_bytes(b'sentinel')
            seen=subprocess.run([binary,*(['--print-interpreter'] if printed else []),
                                 *args,'--output',out,f],capture_output=True)
            stderr=f'patchelf: {error}\n' if error else ''
            assert (seen.returncode,seen.stdout,seen.stderr)==(code,output.encode(),stderr.encode())
            assert f.read_bytes()==data and out.read_bytes()==dest
            digest=lambda b:sha256(b).hexdigest()
            records.append(dict(case=case,print=bool(printed),source=digest(data),output=digest(dest),
                                stdout=output,stderr=stderr,status=code))
    return records

if __name__=='__main__':
    binary=Path(sys.argv[1]).resolve()
    with TemporaryDirectory(prefix='print-phase-controls-') as d:
        report=run(binary,Path(d))
    print(json.dumps(report,indent=2))
