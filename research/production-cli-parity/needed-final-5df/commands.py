"""Check the six pinned two-key edits against their declared object and provider results."""
import argparse, hashlib, json, subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for n in ['editor','fixtures','providers','qemu','sysroot','baseline','out']:
    p.add_argument('--'+n,type=Path,required=True)
a=p.parse_args()
a.out.mkdir()
old=json.loads(a.baseline.read_text())['swapNative']
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def guest(file):
    return subprocess.run([a.qemu,'-L',a.sysroot,'-U','LD_PRELOAD','-E','LD_LIBRARY_PATH='+str(a.providers.resolve()),file],capture_output=True,timeout=30).returncode
out={}
for name,v in old.items():
    s=a.fixtures/name
    if sha(s)!=v['original']:raise ValueError('wrong original '+name)
    dst=a.out/(name+'.elf')
    dst.write_bytes(b'refused');dst.chmod(0o755)
    args=[a.editor,'--replace-needed','libchoice.so','other.so','--replace-needed','other.so','libchoice.so','--output',dst,s]
    edit=subprocess.run(args,capture_output=True,timeout=30)
    row={'source':sha(s),'destination':sha(dst),'exit':edit.returncode,'source_guest':guest(s)}
    assert row['source']==v['original'] and row['destination']==v['target']
    assert row['exit']==v['status'] and row['source_guest']==v['sourceGuest']
    if not edit.returncode:
        row['target_guest']=guest(dst)
        assert row['target_guest']==v['targetGuest']
    out[name]=row
print(json.dumps(out,indent=2))
