from pathlib import Path
import subprocess,shutil,tempfile,hashlib,json
d=Path(__file__).resolve().parent;c=d/'cases';q=c/'kit/usr/bin/qemu-i386-static';sysroot=c/'kit/cross-i386/prefix/usr/i686-linux-gnu'
def run(p,withdraw=False):
 with tempfile.TemporaryDirectory() as temp:
  root=Path(temp)/'moved tree';shutil.copytree(c/'a',root/'a')
  if withdraw:(root/'a/foo.so').unlink()
  dst=root/'app';shutil.copy2(p,dst);dst.chmod(0o755)
  res=subprocess.run([q,'-L',sysroot,dst],capture_output=True);return [res.returncode,res.stdout.decode(),res.stderr.decode().replace(str(root),'[root]')]
rows={}
for rel in ['cases/6ffffefc.linked','cases/upstream.out','baseline-outs/6ffffefc.linked-set','selected-outs/6ffffefc.linked-set','selected-outs/6ffffefc.linked-solo','selected-outs/6ffffefc.mapped-set','selected-outs/6ffffefc.both-set','selected-outs/suffix-solo','selected-outs/duplicate-set','selected-outs/equal-overlap-set','selected-outs/split-index-set','selected-outs/split-stored-set']:
 rows[rel]=[run(d/rel),run(d/rel,True)]
print(json.dumps(rows,indent=2))
