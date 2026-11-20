"""Replay the normal binary and freshly rebuilt source certificate on the same files."""
import gzip,hashlib,json,os,shutil,subprocess,sys
from pathlib import Path
d=Path(__file__).parent.resolve()
sdk,b,native,fx=[Path(x).resolve() for x in sys.argv[1:]]
root=d/'cases';root.mkdir(exist_ok=True)
env=dict(os.environ,LEAN_PATH=':'.join(str(p) for p in [d/'imports',b/'.lake/build/lib/lean',b/'.lake/packages/Cli/.lake/build/lib/lean']))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
hook=d/'src/Probe.lean'
hook.write_text('''import Certify
#eval show IO Unit from do
  let c ← IO.ofExcept (Patchelf.Elf.ClassView.MipsRemoval.certified (← IO.FS.readBinFile "INPUT"))
  IO.FS.writeBinFile "CERT" c.bytes
''')
data={}
for key in ['also-suffix','required','reopened','plain','malformed','writefailure','missing']:
 w=root/key;w.mkdir(exist_ok=True)
 src=w/'INPUT';out=w/'OUT';cg=w/'CERT';sentinel=b'pre-existing destination\n'
 if key!='missing':
  name='required' if key=='required' else 'also-suffix'
  seed=fx/(name+'.in')
  if key=='reopened': src.write_bytes((root/'also-suffix'/'OUT').read_bytes())
  else: src.write_bytes(seed.read_bytes() if seed.exists() else gzip.decompress((fx/(name+'.elf.gz')).read_bytes()))
  if key=='plain':
   source=bytearray(src.read_bytes())
   for i in range(len(source)-10):
    if source[i:i+10]==b'libfoo.so\0':source[i:i+10]=b'libxyz.so\0'
   src.write_bytes(source)
  if key=='malformed':src.write_bytes(b'\x7fELF')
  initial=sha(src)
 if key=='writefailure':
  out.mkdir(exist_ok=True);cg.mkdir(exist_ok=True)
 else:
  out.write_bytes(sentinel);cg.write_bytes(sentinel)
 selected=subprocess.run([sdk/'bin/lean',hook],cwd=w,env=env,capture_output=True,text=True)
 cmd=subprocess.run([native,'--remove-needed','libfoo.so','--output','OUT','INPUT'],cwd=w,capture_output=True,text=True)
 r=dict(native_status=cmd.returncode,cert_status=selected.returncode,native_message=cmd.stderr.strip(),cert_message=(selected.stdout+selected.stderr).replace(str(hook),'Probe.lean').strip())
 if key!='missing':assert sha(src)==initial;r['source']=initial
 if key in ('writefailure','missing'):
  assert selected.returncode and cmd.returncode
 elif key in ('also-suffix','required'):
  assert not cmd.returncode and not selected.returncode and cg.read_bytes()==out.read_bytes()
  hist=fx/(key+'.out')
  if hist.is_file(): r['historical_layout']=dict(sha256=sha(hist),byte_changes=[i for i,(x,y) in enumerate(zip(hist.read_bytes(),out.read_bytes())) if x!=y])
 elif key=='reopened':
  assert not cmd.returncode and out.read_bytes()==src.read_bytes() and selected.returncode and cg.read_bytes()==sentinel
 elif key=='malformed':
  assert selected.returncode and cmd.returncode and cg.read_bytes()==out.read_bytes()==sentinel
 elif key=='plain':
  assert selected.returncode and cg.read_bytes()==sentinel
 if key!='writefailure':
  r['native_dest']=sha(out);r['cert_dest']=sha(cg)
 data[key]=r
(d/'controls.json').write_text(json.dumps(data,indent=2)+'\n')
