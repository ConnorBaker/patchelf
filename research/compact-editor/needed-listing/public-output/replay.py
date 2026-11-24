"""Exercise POSIX stdout and Lean stream effects for the selected named dependency file law."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[3]/'editor/tests'))
import comparison as c


def named_tables(work):
    source = bytearray((work/'stored').read_bytes())
    pool, words, _ = c.dynamic(source)
    first, keep = [struct.unpack_from('<Q',source,i)[0] for i in words[1]]
    shoff, stride, sections = c.sections(source)
    row = list(next(s for s in sections if s[1]==6))
    row[4] = (len(source)+7)&~7
    for name, values in [('all',[0,first,keep]),('late',[0,first,len(pool),keep]),
                         ('one',[first]),('many',[first]*1024)]:
        pairs = [(1,value) for value in values]+[(0,23)]
        payload = b''.join(struct.pack('<QQ',*p) for p in pairs)
        row[5] = len(payload)
        struct.pack_into('<IIQQQQIIQQ',source,shoff+stride,*row)
        target = work/name
        target.write_bytes(source+bytes(row[4]-len(source))+payload)
        assert c.run([work/'load',target]).stdout=='22\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('reference', type=Path)
    parser.add_argument('editors', nargs='+', type=Path)
    parser.add_argument('--lean-project', type=Path, help='compiled editor directory for the Lean IO stream probe')
    args=parser.parse_args()
    tools = [args.reference.resolve(),*(f.resolve() for f in args.editors)]
    with tempfile.TemporaryDirectory(prefix='needed-output-') as td:
        work=Path(td)
        c.libraries(work)
        named_tables(work)
        raw=work/os.fsdecode(b'lib-\xff.so')
        raw.write_bytes((work/'late').read_bytes())
        for tool in tools:
            digest=hashlib.sha256(tool.read_bytes()).hexdigest()
            if tool!=tools[0]:
                c.needed_listing(tools[0],tool,work)
            before=(raw.read_bytes(),raw.stat().st_mtime_ns)
            lookup=c.run([tool,'--print-needed',raw],ok=False,text=False)
            assert (lookup.returncode,lookup.stdout,lookup.stderr)==(1,b'\nlibfirst.so\n',b'patchelf: string table index out of bounds\n')
            assert before==(raw.read_bytes(),raw.stat().st_mtime_ns)
            for label,count in [('one',1),('many',1024)]:
                cmd=[tool,'--print-needed',work/label]
                assert c.run(cmd,text=False).stdout==(c.OLD+'\n').encode()*count
                with open('/dev/full','wb',buffering=0) as full:
                    redirected=subprocess.run(cmd,stdout=full,stderr=subprocess.PIPE,env=c.ENV)
                print(json.dumps([digest,count,redirected.returncode,redirected.stderr.decode()]))
                if count==1 or tool==tools[0]:
                    assert redirected.returncode==0 and not redirected.stderr
                else:
                    assert redirected.returncode==1 and b"no space left on device" in redirected.stderr
        if args.lean_project:
            subprocess.run(['lake','env','lean',here/'Probe.lean'],cwd=args.lean_project.resolve()/'proofs',
                           env=dict(os.environ,ELF_WORLDS=str(work)),check=True)


if __name__=='__main__':
    main()
