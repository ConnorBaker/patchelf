"""Compare the previous and joined normal command, then run the actual MIPS GNU/Linux guest."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for option in ['old','new','ordinary','shared','qemu','sysroot','out']:
    p.add_argument('--'+option, type=lambda s: Path(s).resolve(), required=True)
a = p.parse_args()
a.out.mkdir()
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
def guest(file,lib):
    return subprocess.run([a.qemu,'-L',a.sysroot,'-E','LD_LIBRARY_PATH='+str(lib),file],
                          capture_output=True).returncode
report = {'old':sha(a.old),'new':sha(a.new),'cases':{}}
inputs = [(f,a.ordinary/(f+'.in'),a.ordinary/'lib','libfoo.so',True,x) for f,x in
          [('also-suffix',46),('required',127)]]
inputs.extend((name,a.shared/'source',a.shared/'lib',name,ok,46) for name,ok in
              [('foo.so',True),('absent.so',True),('libfoo.so',False),('altfoo.so',False)])
for case,source,lib,request,ok,new_exit in inputs:
    initial = sha(source)
    row = {'source':initial,'guest_before':guest(source,lib)}
    assert row['guest_before']==46
    for tag,writer in [('old',a.old),('new',a.new)]:
        dest = a.out/(case+'.'+tag)
        sentinel = b'prior destination'
        dest.write_bytes(sentinel)
        c = subprocess.run([writer,'--remove-needed',request,'--output',dest,source],capture_output=True)
        result = {'exit':c.returncode,'digest':sha(dest),'diagnostic':c.stderr.decode().strip()}
        if c.returncode:
            assert dest.read_bytes()==sentinel
        else:
            dest.chmod(0o755)
            result['guest_after']=guest(dest,lib)
        if tag=='new':
            assert (c.returncode==0)==ok
            if ok: assert result['guest_after']==new_exit
            else: assert 'dynamic compaction conflicts' in result['diagnostic']
        if tag=='old' and case in ['also-suffix','required']:
            assert c.returncode and 'MIPS mapped removal' in result['diagnostic']
        row[tag]=result
    assert sha(source)==initial
    report['cases'][case]=row
(a.out/'guest.json').write_text(json.dumps(report,indent=2)+'\n')
