"""Exercise counted removal through the MIPS role fallback using real POSIX argv."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

original, old, joined, qemu, sysroot, out = [Path(x).resolve() for x in sys.argv[1:]]
out.mkdir()
lib = out/'lib'
shutil.copytree(original.parent/'lib',lib,symlinks=True)
name = b'\xffibfoo.so'
os.symlink(b'libfoo.so',os.path.join(os.fsencode(lib),name))
source = out/'source'
raw = original.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='37ee5b470ee375f3f569fa9bac50a9a5de7fb86ac5afd6f7be6eca37dea39f24'
assert raw.count(b'libfoo.so\0')==1
source.write_bytes(raw.replace(b'libfoo.so\0',name+b'\0'))
source.chmod(0o755)
def guest(p):
    return subprocess.run([qemu,'-L',sysroot,'-E','LD_LIBRARY_PATH='+str(lib),p],capture_output=True).returncode
sha=lambda b:hashlib.sha256(b).hexdigest()
assert guest(source)==46
lines = {'source':sha(source.read_bytes()),'source_guest':46,'old':sha(old.read_bytes()),'joined':sha(joined.read_bytes()),'cases':{}}
response = out/'response'
response.write_bytes(name+b'\0ignored')
for key,operand,changes in [('literal-ff',name,True),('replacement-utf8','�ibfoo.so'.encode(),False),
                            ('response-nul',b'@'+os.fsencode(response),False)]:
    result={}
    for label,writer in [('old',old),('joined',joined)]:
        dest=out/(key+'.'+label)
        dest.write_bytes(b'prior')
        c=subprocess.run([os.fsencode(writer),b'--remove-needed',operand,b'--output',os.fsencode(dest),os.fsencode(source)],capture_output=True)
        b=dest.read_bytes()
        row=dict(exit=c.returncode,sha256=sha(b),stderr=c.stderr.decode().strip())
        if label=='old' and changes:
            assert c.returncode and b==b'prior'
        else:
            assert c.returncode==0 and (b!=source.read_bytes())==changes
            dest.chmod(0o755);row['guest']=guest(dest);assert row['guest']==46
        result[label]=row
    lines['cases'][key]=result
(out/'counted.json').write_text(json.dumps(lines,indent=2)+'\n')
