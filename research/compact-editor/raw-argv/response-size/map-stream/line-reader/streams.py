"""Check the stopping event of a byte rename-map reader against upstream and the prior command."""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile

def run(*args, **kw):
    return subprocess.run(args, capture_output=True, **kw)

def lookup(path, names, result_type='c_int'):
    code = """import ctypes as c, sys, json
lib = c.CDLL(sys.argv[1])
sym = c.CDLL(None).dlsym
sym.restype, sym.argtypes = c.c_void_p, [c.c_void_p,c.c_char_p]
answers = []
for word in sys.argv[3:]:
    address = sym(lib._handle, bytes.fromhex(word))
    answer = c.CFUNCTYPE(getattr(c,sys.argv[2]))(address)() if address else None
    answers.append(answer.decode() if isinstance(answer, bytes) else answer)
print(json.dumps(answers))"""
    return json.loads(run(sys.executable, '-c', code, path, result_type, *(n.hex() for n in names), check=True).stdout)

def package(path, name):
    asm = run('cc', '-S', '-fPIC', '-nostdlib', '-xc', '-', '-o', '-', input=b'int old_api(void){return 73;}', check=True).stdout
    run('cc','-shared','-fPIC','-nostdlib','-Wl,--hash-style=both','-o',path,'-x','assembler','-',
        input=asm.replace(b'old_api', b'"' + name + b'"'), check=True)
    assert lookup(path, [name]) == [73]

def matrix(programs, folder):
    raw = (b'old_\xffapi', b'new_\xfeapi')
    plain = (b'old_api', b'new_api')
    for names in (plain, raw):
        obj, out = folder/'original.so', folder/'edited.so'
        package(obj, names[0])
        row = b' '.join(names) + b'\n'
        older = b"Name '" + names[0] + b"' appears twice in the map file"
        tests = [
            ('blank', row+b'\n', None, None),
            ('space', row+b' \t\r\ninvalid\n', None, None),
            ('missing', names[0]+b'\n', None, b':1: Map file line is missing the second element'),
            ('duplicate', row+names[0]+b' x@v\n', None, b':2: '+older),
            ('version', names[0]+b' '+names[1]+b'@v\n', None, b':1: Name pair contains version tag: '+b' '.join(names)+b'@v'),
            ('unfinished', row[:-1], b'\n\n', None)
        ]
        for label, tool in programs:
            for test, initial, suffix, error in tests:
                out.write_bytes(b'prior')
                with subprocess.Popen([tool,'--rename-dynamic-symbols','/dev/stdin','--output',out,obj], stdin=subprocess.PIPE,
                                      stdout=subprocess.PIPE,stderr=subprocess.PIPE) as child:
                    try:
                        child.stdin.write(initial)
                        child.stdin.flush()
                        if suffix:
                            try:
                                child.wait(.15)
                            except subprocess.TimeoutExpired:
                                pass
                            else:
                                raise AssertionError('processed unterminated line with writer open')
                            child.stdin.write(suffix)
                            child.stdin.flush()
                        try:
                            status = child.wait(1 if label=='previous' else 4)
                            open_result = True
                        except subprocess.TimeoutExpired:
                            open_result = False
                            child.stdin.close()
                            status = child.wait(4)
                        assert open_result == (label!='previous'), (label, test, open_result)
                        assert (status,child.stdout.read(),child.stderr.read()) == (
                            int(error is not None), b'', b'patchelf: /dev/stdin'+error+b'\n' if error else b''), (label,test,status)
                        if error:
                            assert out.read_bytes() == b'prior'
                        else:
                            assert lookup(out,names) == [None,73], (label,test,names)
                    finally:
                        if child.poll() is None:
                            child.kill()
            mapping = folder/os.fsdecode(b'raw-map-\xfd')
            for ending in [b'', b'\n', b'\n\nignored', b' unused-field\n']:
                mapping.write_bytes(row[:-1]+ending)
                run(tool,'--rename-dynamic-symbols',mapping,'--output',out,obj, check=True)
                assert lookup(out, names) == [None,73]
            for path in [folder, '/dev/null']:
                ans = run(tool, '--rename-dynamic-symbols', path, '--version', check=True)
                assert ans.stdout.startswith(b'patchelf')
            print(label, 'raw' if names==raw else 'ascii', '6 streams (3 errors), 4 EOF/raw-path cases, directory and null',flush=True)

if __name__=='__main__':
    tools = list(zip(['upstream','previous','candidate'],[Path(p).resolve() for p in sys.argv[1:]],strict=True))
    with tempfile.TemporaryDirectory() as work:
        matrix(tools, Path(work))
