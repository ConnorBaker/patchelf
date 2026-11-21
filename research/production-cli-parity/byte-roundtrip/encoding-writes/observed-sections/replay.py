"""Rebuild both alternatives against one private 24-module writer/parser dependency closure."""
import functools
import gzip
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo, sdk = [Path(p).resolve() for p in sys.argv[1:]]
before = 'b61dc956d23b8caf5b8bed53e8d147a956021fec'
after = '675e4abd0dd5cbd4e9f9af835e59eade574550ca'
packet = 'research/production-cli-parity/byte-roundtrip/encoding-writes'
root = 'Patchelf.Elf.ByteRoundtrip'

def git(spec):
    return subprocess.check_output(['git', '-C', repo, 'show', spec])

def sha(data):
    return hashlib.sha256(data).hexdigest()

catalog = json.loads(gzip.decompress(git('b8c3186fc:'+packet+'/bindings.json.gz')))

def headers(rev):
    source=git(rev+':lean/Patchelf/Elf/ByteRoundtrip.lean').decode()
    names=re.findall(r'^theorem (\S+)',source,re.M)
    matches=re.finditer(r'^theorem (\S+).*?(?= := by| := rfl| :=\n| where\n| := ⟨)',
                        source,flags=re.S|re.M)
    result={m[1]:m[0].split() for m in matches}
    assert len(names)==len(result)==64 and set(names)==set(result)
    return result

assert headers(before)==headers(after)

with tempfile.TemporaryDirectory(prefix='patchelf-roundtrip-') as tmp:
    work = Path(tmp)
    env = dict(os.environ, LEAN_PATH=str(work), PATH=str(sdk)+os.pathsep+os.environ['PATH'])
    def run(*args, capture=False):
        result = subprocess.run(args, cwd=work, env=env, capture_output=capture)
        if result.returncode and capture:
            sys.stderr.buffer.write(result.stdout + result.stderr)
        result.check_returncode()
        return result.stdout
    def compile(src):
        run(sdk/'lean', '-s', '131072', '-DwarningAsError=true', '-o', src.with_suffix('.olean'), src)
    @functools.cache
    def bound(mod):
        src = Path(*mod.split('.')).with_suffix('.lean')
        row = catalog[mod]
        for child in row['direct']:
            bound(child)
        path = work/src
        path.parent.mkdir(parents=True, exist_ok=True)
        old = git(before+':lean/'+str(src))
        if mod != root:
            assert old == git(after+':lean/'+str(src))
            assert sha(old) == row['source'], mod
        path.write_bytes(old)
        compile(src)
        deps = run(sdk/'lean', '--deps', src, capture=True).decode().splitlines()
        edges = {'.'.join(p.relative_to(work).with_suffix('').parts)
                 for p in map(Path, deps) if p.is_relative_to(work)}
        assert edges == set(row['direct']), mod
    bound(root)
    target = Path(*root.split('.'))
    input = work/'input'
    input.write_bytes(git('2b4b49d3:tests/no-rpath-prebuild/no-rpath-amd64'))
    observe = work/'Observe.lean'
    observe.write_bytes(git('b8c3186fc:'+packet+'/Observe.lean'))
    controls={}
    for rev in (before, after):
        if rev == after:
            (work/target.with_suffix('.lean')).write_bytes(git(after+':lean/'+str(target)+'.lean'))
            compile(target.with_suffix('.lean'))
        adapter = git(before+':lean/Patchelf/Elf/OpAdapterPreservation.lean').decode()
        body = adapter.split('theorem encode_roundtrip_via_normalized', 1)[1].split('/--', 1)[0]
        caller = work/'Caller.lean'
        caller.write_text('import Patchelf.Elf.ByteRoundtrip\nopen Patchelf.Elf\n' +
                          'theorem encode_roundtrip_via_normalized'+body +
                          '#print axioms encode_roundtrip_via_normalized\n' +
                          '#print axioms Patchelf.Elf.parse_encode_roundtrip_witness\n')
        audit=run(sdk/'lean','-DwarningAsError=true','-o','Caller.olean',caller,capture=True)
        assert b'sorryAx' not in audit
        run(sdk/'leanchecker',root,'Caller')
        obs=run(sdk/'lean','--run',observe,input,capture=True)
        assert obs == git('b8c3186fc:'+packet+'/observations.log')
        rows=run(sdk/'lean','--run',here/'Sections.lean',input,capture=True)
        ir=(work/target.with_suffix('.ir')).read_bytes()
        controls[rev]=(rows,ir)
        print(rev,rows.decode(), 'IR bytes and SHA256',len(ir),sha(ir),flush=True)
    assert controls[before] == controls[after]
