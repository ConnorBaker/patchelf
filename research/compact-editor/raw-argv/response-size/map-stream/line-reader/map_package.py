"""Exercise and time real exported-name maps on the public command."""
from pathlib import Path
import hashlib
import json
import statistics
import sys
import tempfile
import time
from streams import run, lookup

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def exported(path):
    rows = run('nm','-D','--defined-only','-P',path,check=True).stdout.splitlines()
    return sorted({r.split()[0].split(b'@')[0] for r in rows})

def main(tools, work):
    library = Path('/usr/lib/aarch64-linux-gnu/libz.so.1').resolve()
    names = [b'zlibVersion', b'zlibFreshApi']
    expected = lookup(library,names,'c_char_p')
    assert expected[0] and expected[1] is None
    print('original', library, digest(library), expected, flush=True)
    for src in [library, library.with_name('libcrypto.so.3')]:
        symbols = exported(src)
        path = work/'real.map'
        path.write_bytes(b''.join(n+b' '+(names[1] if n==names[0] else n)+b'\n' for n in symbols))
        print(src.name, len(symbols), path.stat().st_size, digest(path), flush=True)
        for label,tool in tools:
            times=[]
            for _ in range(8):
                start=time.perf_counter()
                run(tool,'--rename-dynamic-symbols',path,'--version',check=True)
                times.append(time.perf_counter()-start)
            print(label, 'median milliseconds', round(statistics.median(times[1:])*1000,2),flush=True)
            if src==library:
                out=work/'edited.so'
                run(tool,'--rename-dynamic-symbols',path,'--output',out,src,check=True)
                assert lookup(out,names,'c_char_p')==[None,expected[0]]
                print(label,'publication',digest(out),[None,expected[0]],flush=True)

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as folder:
        main(list(zip(['upstream','previous','candidate'],[Path(p).resolve() for p in sys.argv[1:]],strict=True)), Path(folder))
