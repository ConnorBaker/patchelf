"""Exercise a real PPC64 provider directory named by a raw POSIX operand."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

p=argparse.ArgumentParser(description=__doc__)
for k in ('candidate','baseline','upstream','fixtures','qemu','loader'):
    p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args()
def call(cmd,wd):
    return subprocess.run(cmd,cwd=wd,env={'PATH':os.defpath,'LC_ALL':'C'},capture_output=True,timeout=15)
sha=lambda b:hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory() as tmp:
    wd=Path(tmp)
    source=a.fixtures/'main'
    body=bytearray(source.read_bytes())
    assert sha(body)=='306b413d09dbdc99e2b86e1d6b0f0b0e5492a3a762a2b90739cc1b77c66eef74'
    old=call([a.upstream,'--print-rpath',source],wd).stdout.rstrip(b'\n')
    assert body.count(old)==1
    body[body.index(old)]=255
    assert body[0x380:0x390]==bytes.fromhex('4e800020000000000000000000000000')
    body[0x380:0x390]=bytes.fromhex('380000013860002a4400000200000000')
    src=wd/'source';src.write_bytes(body);src.chmod(0o755)
    loader=call([a.upstream,'--print-interpreter',source],wd).stdout.decode().strip()
    assert loader.startswith('/nix/store/') and '..' not in Path(loader).parts
    root=wd/'sysroot';interp=root/loader.lstrip('/');interp.parent.mkdir(parents=True);shutil.copy2(a.loader,interp)
    component=b'tail-\xfe'; directory=wd/os.fsdecode(component);directory.mkdir()
    provider=directory/'libtest.so';shutil.copy2(a.fixtures/'libtest.so',provider)
    for replacement in ('renamed.so','test.so'):
        shutil.copy2(provider,directory/replacement)
    (wd/'arg').write_bytes(component)
    guest=lambda path:call([a.qemu,'-L',root,path],wd).returncode
    assert guest(src)==127
    rows=[]
    for role,writer in [('parent',a.baseline),('candidate',a.candidate),('upstream',a.upstream)]:
        cases = [
            ('literal', [b'--add-rpath',component], b'libtest.so'),
            ('file', [b'--add-rpath',b'@arg'], b'libtest.so'),
            ('and-needed', [b'--add-rpath',component,b'--replace-needed',b'libtest.so',b'renamed.so'], b'renamed.so'),
            ('stored-and-needed', [b'--add-rpath',component,b'--replace-needed',b'libtest.so',b'test.so'], b'test.so'),
        ]
        for mode,opts,wanted in cases:
            out=wd/'out';sentinel=b'unwritten';out.write_bytes(sentinel);out.chmod(0o755)
            edit=call([writer,*opts,b'--output',out,src],wd)
            row={'case':mode,'role':role,'status':edit.returncode}
            if edit.returncode:
                row.update(reason=edit.stderr.decode(errors='replace').strip(),unchanged=out.read_bytes()==sentinel)
                assert row['unchanged']
            else:
                path=call([a.upstream,'--print-rpath',out],wd)
                deps=call([a.upstream,'--print-needed',out],wd)
                row.update(output=sha(out.read_bytes()),path=path.stdout.hex(),needed=deps.stdout.hex(),guest=guest(out))
                assert path.returncode==0 and path.stdout==(b'\xff'+old[1:]+b':'+component+b'\n')
                assert deps.returncode==0 and deps.stdout==wanted+b'\n'
                assert row['guest']==42
            assert src.read_bytes()==body
            rows.append(row)
    print(json.dumps({'source':sha(body),'original_guest':127,'world_component':component.hex(),'rows':rows},indent=2))
