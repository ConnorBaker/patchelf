"""Exercise the literal ordinary command and run the package under QEMU MIPS."""
from pathlib import Path
import argparse, hashlib, json, shutil, subprocess as sp
p = argparse.ArgumentParser()
for k in ('command','qemu','sysroot','inputs','destination'):
    p.add_argument(k,type=Path)
a = p.parse_args()
out, inputs = a.destination.resolve(), a.inputs.resolve()
out.mkdir(parents=True,exist_ok=False)
expect = json.loads(Path(__file__).with_name('matching.json').read_text())
report = {}
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
for n, e in expect.items():
    src = inputs / (n+'.so')
    assert sha(src) == e['source'], n
    d = out/n
    d.mkdir()
    target=d/'output'
    target.write_bytes(b'SENTINEL')
    edit=sp.run([a.command.resolve(),'--add-debug-tag','--output',target,src],capture_output=True)
    assert (edit.returncode==0)==bool(e['certified']), (n,edit.stderr)
    assert sha(target)==e['normal'], n
    shutil.copy(inputs/'libbar',d/'libbar.so')
    guests=[]
    for f in ([src,target] if edit.returncode==0 else [src]):
        shutil.copy(f if n=='full-relative' else inputs/'source',d/'program')
        shutil.copy(inputs/'libfoo' if n=='full-relative' else f,d/'libfoo.so')
        (d/'program').chmod(0o755)
        guest=sp.run([a.qemu.resolve(),'-L',a.sysroot.resolve(),'-E','LD_LIBRARY_PATH='+str(d),d/'program'],capture_output=True)
        assert guest.returncode==46,(n,f,guest.stderr)
        guests.append(guest.returncode)
    report[n]={'command':edit.returncode,'output':sha(target),'guest':guests}
print(json.dumps(report,indent=2))
