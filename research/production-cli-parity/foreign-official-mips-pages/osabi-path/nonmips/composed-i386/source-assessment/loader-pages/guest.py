import sys,os,shutil,subprocess,hashlib,tempfile,json
from pathlib import Path
q,lib=map(Path,sys.argv[1:3]);outs=list(map(Path,sys.argv[3:]));rows=[]
for out in outs:
 with tempfile.TemporaryDirectory() as tmp:
  w=Path(tmp);(w/'sys/lib').mkdir(parents=True);shutil.copy2(lib/'ld-linux.so.2',w/'sys/lib/ld-linux.so.2')
  p=w/'staging';(p/'libs').mkdir(parents=True);shutil.copy2(out,p/'app');(p/'app').chmod(0o755);shutil.copy2(lib/'libc.so.6',p/'libs')
  def run(p):return subprocess.run([q,'-L',w/'sys',p/'app'],capture_output=True,env={'LC_ALL':'C'})
  initial=run(p);p.rename(w/'moved');p=w/'moved';moved=run(p);(p/'libs/libc.so.6').unlink();missing=run(p)
  row=dict(file=out.name,sha=hashlib.sha256(out.read_bytes()).hexdigest(),qemu=hashlib.sha256(q.read_bytes()).hexdigest(),libc=hashlib.sha256((lib/'libc.so.6').read_bytes()).hexdigest(),interpreter=hashlib.sha256((lib/'ld-linux.so.2').read_bytes()).hexdigest(),results=[(r.returncode,r.stdout.decode(),r.stderr.decode()) for r in [initial,moved,missing]])
  print(json.dumps(row),flush=True);assert initial.stdout==moved.stdout==b'Hello world\n' and initial.returncode==moved.returncode==0 and missing.returncode==127
