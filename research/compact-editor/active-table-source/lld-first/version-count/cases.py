"""Run original-version-table variants through the two ordinary editors and the versioned consumer."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PACKAGE = runpy.run_path(str(HERE.parent / 'package' / 'moved.py'))
SELECTED = PACKAGE['LEAN']
ORIGINAL = '291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa'
SHARED = '0387d0b558d7cbe801139e43447b1f805d505750f35d6a527e297d84cffe6c0d'
DISJOINT = '89dc803f9bfdcdf737b3ab227461a6f0719ac4671f384e745b6234ab91be90d5'
NEED, DEF = 0x6ffffffe, 0x6ffffffd
SH = struct.Struct('<IIQQQQIIQQ')
U32 = struct.Struct('<I')


def table(src, kind):
    shoff, = struct.unpack_from('<Q',src,40)
    width, count = struct.unpack_from('<HH',src,58)
    assert width == SH.size
    row, = [s for i in range(count) if (s := SH.unpack_from(src,shoff+i*width))[1] == kind]
    return row[4], row[5], row[7]


def change(src, kind, mode):
    buf = bytearray(src)
    at, size, count = table(src,kind)
    assert count == 2
    if kind == NEED:
        assert size == 80
        a,b,x,y,z = [src[at+j:at+j+16] for j in range(0,size,16)]
        if mode == 'interleaved':
            buf[at:at+size] = a+x+b+y+z
            for p,off in [(8,16),(12,32),(40,16)]:
                U32.pack_into(buf,at+p,off)
        elif mode == 'reversed-aux':
            buf[at:at+size] = a+b+y+z+x
            for p,off in [(8,64),(24,16)]:
                U32.pack_into(buf,at+p,off)
        elif mode == 'header-alias':
            U32.pack_into(buf,at+8,16)
        elif mode == 'aux-alias':
            U32.pack_into(buf,at+8,64)
        elif mode == 'end':
            U32.pack_into(buf,at+24,64)
        elif mode == 'link':
            U32.pack_into(buf,at+12,0)
        else:
            raise ValueError(mode)
    else:
        assert mode=='reversed-aux' and size == 56
        base = [src[at+i:at+j] for i,j in [(0,20),(20,28),(28,48),(48,56)]]
        a,x,b,y = base
        buf[at:at+size] = a+b+y+x
        for p,off in [(12,48),(16,20),(32,20)]:
            U32.pack_into(buf,at+p,off)
    return bytes(buf)


def run(argv, env=None):
    return subprocess.run(argv,env=env or PACKAGE['FIXED'],capture_output=True)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check(candidate, work, candidate_digest=DISJOINT):
    assert sha(candidate.read_bytes()) == candidate_digest and sha(SELECTED.read_bytes()) == ORIGINAL
    PACKAGE['build'](work)
    src = (work/'versioned/existing/vexe-lld').read_bytes()
    p = work/'bin'
    p.mkdir()
    shutil.copytree(work/'libraries/old',work/'old')
    shutil.copytree(work/'libraries/lib',work/'lib')
    input_file, output = p/'original',p/'edited'
    interleaved = change(src,NEED,'interleaved')
    cases = {'packed-N':src, 'interleaved-N':interleaved,
             'reversed-N':change(src,NEED,'reversed-aux'),
             'reversed-D':change(interleaved,DEF,'reversed-aux')}
    for bad in ('header-alias','aux-alias','end','link'):
        cases[bad]=change(src,NEED,bad)
    result={}
    for case, data in cases.items():
        input_file.write_bytes(data)
        input_file.chmod(0o755)
        valid = case in ('packed-N','interleaved-N','reversed-N','reversed-D')
        row={'source':sha(data)}
        if valid:
            seen = run([input_file])
            assert (seen.returncode,seen.stdout)==(0,b'42 31'), (case,seen.stderr)
        for tool,name in [(SELECTED,'old'),(candidate,'new')]:
            for print_old in [False,True]:
                output.write_bytes(b'destination sentinel')
                args=([tool,'--print-rpath'] if print_old else [tool])
                proc=run(args+['--set-rpath',PACKAGE['REQUESTED'],'--output',output,input_file])
                assert proc.stdout == ((PACKAGE['OLD']+'\n').encode() if print_old else b'')
                assert bool(proc.returncode) != (valid and (name=='new' or case=='interleaved-N')), (case,name,proc.stderr)
                if proc.returncode:
                    assert output.read_bytes()==b'destination sentinel'
                    state = proc.stderr.decode().strip()
                else:
                    output.chmod(0o755)
                    live = run([output])
                    assert (live.returncode,live.stdout)==(0,b'42 79')
                    assert run([tool,'--print-rpath',output]).stdout==(PACKAGE['REQUESTED']+'\n').encode()
                    state = sha(output.read_bytes())
                assert row.setdefault(name,state) == state
        if case=='interleaved-N':
            assert row['old']==row['new']
        result[case]=row
    return result


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('candidate',type=Path)
    parser.add_argument('--shared',action='store_true')
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='patchelf-version-chains-') as t:
        print(json.dumps(check(args.candidate.resolve(),Path(t),SHARED if args.shared else DISJOINT),indent=2,sort_keys=True))
