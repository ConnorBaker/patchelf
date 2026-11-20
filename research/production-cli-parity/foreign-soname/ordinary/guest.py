"""Actual s390x symbol call through the package's chosen SONAME and guest loader."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

p = argparse.ArgumentParser()
for key in ('library','editor','upstream','assembler','linker','qemu','loader','glibc','tool-libs','work'):
    p.add_argument('--'+key,required=True,type=Path)
a = p.parse_args()
a.work.mkdir()
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
assert sha(a.library) == 'fa0716c8ae604688134746e733229bfda395f48acab5c3b831fb13544396f8c2'
env = dict(os.environ,LD_LIBRARY_PATH=str(a.tool_libs))
source = Path(__file__).with_name('s390x-client.S')
obj = a.work/'client.o'
subprocess.run([a.assembler,'-o',obj,source],env=env,check=True,capture_output=True)
records = []
for label,args,name in [('identity',['--set-soname','libz.so.1'],'libz.so.1'),
                        ('short',['--set-soname','z.so'],'z.so'),
                        ('long',['--set-soname','libz-0123456789abcdef.so.1'],'libz-0123456789abcdef.so.1'),
                        ('combined',['--set-soname','libz-0123456789abcdef.so.1','--set-rpath','$ORIGIN/../lib'],'libz-0123456789abcdef.so.1')]:
    for tool,exe in [('upstream',a.upstream),('lean',a.editor)]:
        directory = a.work/(label+'-'+tool)
        directory.mkdir()
        library = directory/name
        before = sha(a.library)
        edit = subprocess.run([exe,*args,'--output',library,a.library],capture_output=True)
        assert edit.returncode == 0,edit.stderr
        assert sha(a.library) == before
        client = directory/'client'
        subprocess.run([a.linker,'-dynamic-linker','/lib/ld64.so.1','--no-as-needed','--allow-shlib-undefined',
                        '-o',client,obj,library.resolve()],env=env,check=True,capture_output=True)
        dynamic = subprocess.check_output(['readelf','-dW',client],text=True)
        needed = re.findall(r'\(NEEDED\).*\[(.*?)\]',dynamic)
        assert needed == [name],needed
        command = [a.qemu,a.loader,'--inhibit-cache','--library-path',str(directory.resolve())+':'+str(a.glibc.resolve())]
        listing = subprocess.run([*command,'--list',client],capture_output=True,text=True)
        assert listing.returncode == 0,listing.stderr
        assert str(library.resolve()) in listing.stdout,listing.stdout
        call = subprocess.run([*command,client],capture_output=True)
        assert call.returncode == 0,(label,tool,call.returncode,call.stderr)
        records.append({'label':label,'tool':tool,'edit_status':edit.returncode,'library_sha256':sha(library),
                        'client_sha256':sha(client),'needed':needed,'loader_list':listing.stdout,
                        'call_status':call.returncode})
result = {'inputs':{key:sha(getattr(a,key)) for key in ('library','editor','upstream','assembler','linker','qemu','loader')},
          'glibc_libc_sha256':sha(a.glibc/'libc.so.6'),'assembly_sha256':sha(source),
          'cases':records,'calls_passed':len(records),'expected_call':'zlibVersion() returns exactly 1.3.1 including NUL'}
(a.work/'results.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'calls_passed':len(records),'report':str(a.work/'results.json')}))
