"""Discriminate a DYNAMIC-only suffix replacement whose old cache descriptor names the previous DSO."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--tool',type=Path,required=True)
p.add_argument('--out',type=Path,required=True)
p.add_argument('--cc',default='cc')
a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=True)
work=Path(tempfile.mkdtemp(prefix='suffix note ',dir=a.out.resolve()))
env={k:v for k,v in os.environ.items() if k in ('PATH','HOME','LANG','LC_ALL')}
def run(cmd,*,text=None,check=True):
    return subprocess.run(list(map(str,cmd)),cwd=work,env=env,input=text,capture_output=True,text=True,check=check)
tool=a.tool.resolve()
run([a.cc,'-x','c','-','-shared','-fPIC','-nostdlib','-Wl,-soname,libalpha.so','-o','libalpha.so'],
    text='int key(void){return 7;}\n')
run([a.cc,'-x','c','-','-shared','-fPIC','-nostdlib','-L.','-Wl,--no-as-needed,-lalpha,-rpath,$ORIGIN','-o','source.so'],
    text='extern int key(void); int lookup(void){return key();}\n')
run([tool,'--build-resolution-cache','--output','cached.so','source.so'])
digest=lambda b:hashlib.sha256(b).hexdigest()
data=lambda f:(work/f).read_bytes()
def note(b):
    base=struct.unpack_from('<Q',b,40)[0];stride,n,strings=struct.unpack_from('<HHH',b,58)
    sections=[struct.unpack_from('<IIQQQQIIQQ',b,base+stride*i) for i in range(n)]
    f=sections[strings];names=b[f[4]:f[4]+f[5]]
    for s in sections:
        if names[s[0]:].split(b'\0',1)[0]==b'.note.nixos.ldcache':
            return b[s[4]:s[4]+s[5]]
before=note(data('cached.so'));assert b'libalpha.so\0' in before
run([tool,'--replace-needed','libalpha.so','alpha.so','--output','target.so','cached.so'])
assert run([tool,'--print-needed','target.so']).stdout=='alpha.so\n'
after=note(data('target.so'))
attempt=run([tool,'--build-resolution-cache','--output','reissue.so','target.so'],check=False)
if after is None:
    assert attempt.returncode==0 and b'alpha.so\0' in note(data('reissue.so')) and b'libalpha.so\0' not in note(data('reissue.so'))
else:
    assert after==before and attempt.returncode!=0 and 'already present' in attempt.stderr
out=work/'suffix-cache.json'
out.write_text(json.dumps(dict(tool_sha256=digest(tool.read_bytes()),source_sha256=digest(data('cached.so')),
     output_sha256=digest(data('target.so')),old_descriptor=before.hex(),old_note_retained=(after==before),
     rebuild_exit=attempt.returncode,rebuild_error=attempt.stderr.strip()),indent=2)+'\n');print(out)
