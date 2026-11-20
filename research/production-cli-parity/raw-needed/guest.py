"""Real s390x zlib calls distinguish raw NEEDED names from replacement characters."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

p = argparse.ArgumentParser()
for key in ('library','candidate','upstream','assembler','linker','qemu','loader','glibc','tool-libs','work'):
    p.add_argument('--'+key,required=True,type=Path)
p.add_argument("--stored-only", action="store_true")
a = p.parse_args()
a.work.mkdir()
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
before = sha(a.library)
ff, utf8, fe = b'lib\xff.so', b'lib\xef\xbf\xbd.so', b'lib\xfe.so'
assembly = Path(__file__).parents[1]/'foreign-soname'/'ordinary'/'s390x-client.S'
obj = a.work/'client.o'
tool_env = dict(os.environ,LD_LIBRARY_PATH=str(a.tool_libs))
subprocess.run([a.assembler,'-o',obj,assembly],env=tool_env,check=True,capture_output=True)
guest_env = {k:v for k,v in os.environ.items() if k not in ('LD_LIBRARY_PATH','LD_PRELOAD','LD_AUDIT')}
prepared = a.work/'prepared.so'
subprocess.run([a.upstream,b'--add-needed',ff,b'--add-needed',utf8,b'--output',prepared,a.library],check=True,capture_output=True)
body = a.work/'counted'; body.write_bytes(ff+b'\x00tail-\xfd')
cases = [
    ('raw',a.library,[b'--add-needed',ff],[ff],True,b'libz.so.1'),
    ('utf8-missing',a.library,[b'--add-needed',utf8],[ff],False,b'libz.so.1'),
    ('utf8',a.library,[b'--add-needed',utf8],[utf8],True,b'libz.so.1'),
    ('remove-raw',prepared,[b'--remove-needed',ff],[utf8],True,b'libz.so.1'),
    ('remove-utf8',prepared,[b'--remove-needed',utf8],[ff],True,b'libz.so.1'),
    ('counted',a.library,[b'--add-needed',b'@'+bytes(body)],[ff],True,b'libz.so.1'),
    ('compound',a.library,[b'--set-soname',fe,b'--add-needed',ff],[ff],True,fe)]
if a.stored_only:
    cases = [
        ('stored-add',prepared,[b'--add-needed',ff],[ff,utf8],True,b'libz.so.1'),
        ('stored-swap',prepared,[b'--remove-needed',ff,b'--add-needed',ff],[ff,utf8],True,b'libz.so.1'),
        ('stored-two',prepared,[b'--add-needed',ff,b'--add-needed',utf8],[ff,utf8],True,b'libz.so.1')]
records = []
for label,src,args,providers,success,name in cases:
    source_hash = sha(src)
    for tool in ('upstream','candidate'):
        directory = a.work/(label+'-'+tool); directory.mkdir()
        library = directory/'edited.so'
        edit = subprocess.run([getattr(a,tool),*args,b'--output',library,src],capture_output=True)
        assert edit.returncode == 0,(label,tool,edit.stderr)
        assert sha(src) == source_hash
        if label == 'counted':
            assert body.read_bytes()+b'\x00' in library.read_bytes()
        os.symlink(b'edited.so',os.fsencode(directory)+b'/'+name)
        for provider in providers:
            os.symlink(os.fsencode((a.glibc/'libc.so.6').resolve()),os.fsencode(directory)+b'/'+provider)
        client = directory/'client'
        subprocess.run([a.linker,'-dynamic-linker','/lib/ld64.so.1','--no-as-needed','--allow-shlib-undefined',
                        '-o',client,obj,library.resolve()],env=tool_env,check=True,capture_output=True)
        dynamic = subprocess.check_output(['readelf','-dW',client])
        needed = re.findall(rb'\(NEEDED\).*\[(.*?)\]',dynamic)
        assert needed == [name],(label,tool,needed,name)
        command = [a.qemu,a.loader,'--inhibit-cache','--library-path',str(directory.resolve())+':'+str(a.glibc.resolve())]
        listing = subprocess.run([*command,'--list',client],env=guest_env,capture_output=True)
        call = subprocess.run([*command,client],env=guest_env,capture_output=True)
        if success:
            assert listing.returncode == 0,(label,tool,listing.stderr)
            assert os.fsencode(library.resolve().parent)+b'/' + name in listing.stdout
            assert call.returncode == 0,(label,tool,call.returncode,call.stderr)
        else:
            assert listing.returncode != 0 and utf8 in listing.stderr,(label,tool,listing.stderr)
            assert call.returncode != 0 and utf8 in call.stderr,(label,tool,call.stderr)
        records.append({'label':label,'tool':tool,'args_hex':[x.hex() for x in args],
                        'source_sha256':source_hash,'library_sha256':sha(library),'client_sha256':sha(client),
                        'needed_hex':[x.hex() for x in needed],'providers_hex':[x.hex() for x in providers],
                        'expected_success':success,'list_status':listing.returncode,'call_status':call.returncode,
                        'list_stdout_hex':listing.stdout.hex(),'list_stderr_hex':listing.stderr.hex(),
                        'call_stderr_hex':call.stderr.hex()})
assert sha(a.library) == before
result = {'inputs':{key:sha(getattr(a,key)) for key in ('library','candidate','upstream','assembler','linker','qemu','loader')},
          'glibc_libc_sha256':sha(a.glibc/'libc.so.6'),'assembly_sha256':sha(assembly),
          'cases':records,'passed':len(records),'success_calls':sum(x['expected_success'] for x in records),
          'expected_call':'zlibVersion() returns exactly 1.3.1 including NUL; missing genuine U+FFFD request fails by its own raw name'}
(a.work/'results.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'passed':len(records),'report':str(a.work/'results.json')}))
