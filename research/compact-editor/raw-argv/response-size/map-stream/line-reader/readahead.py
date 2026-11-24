"""A second open of the same pipe can observe the first parser's discarded read-ahead."""
from pathlib import Path
import fcntl, os, sys, tempfile
from streams import package, lookup, run

with tempfile.TemporaryDirectory() as folder:
    work = Path(folder)
    obj, out = work/'source.so', work/'result.so'
    package(obj,b'old_api')
    for boundary in (4095,4096,8191):
        payload=b'\n'+b' '*(boundary-1)+b'old_api new_api\n\n'
        for label, tool in zip(('upstream','previous','byte','getline','ifstream'),sys.argv[1:],strict=True):
            r,w=os.pipe()
            with os.fdopen(r,'rb',buffering=0) as reader, os.fdopen(w,'wb',buffering=0) as writer:
                capacity=fcntl.fcntl(w,fcntl.F_GETPIPE_SZ)
                if capacity<len(payload): fcntl.fcntl(w,fcntl.F_SETPIPE_SZ,len(payload))
                assert writer.write(payload)==len(payload)
                writer.close()
                result=run(Path(tool).resolve(),'--rename-dynamic-symbols','/dev/stdin','--rename-dynamic-symbols','/dev/stdin',
                           '--output',out,obj, stdin=reader)
                verdict=(result.returncode,result.stderr,lookup(out,[b'old_api',b'new_api']) if result.returncode==0 else None)
                expected_old = (boundary != 8191 if label in ('upstream', 'ifstream') else
                                True if label == 'previous' else boundary == 4095)
                assert verdict == (0,b'', [73,None] if expected_old else [None,73]), (boundary,label,verdict)
                print(boundary,label,verdict,len(reader.read()),'unread',flush=True)
