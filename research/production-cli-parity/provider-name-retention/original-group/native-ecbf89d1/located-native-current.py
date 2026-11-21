from pathlib import Path
import subprocess,json,hashlib,os
D=Path(__file__).parent;expect=json.loads((D/'vm-outputs.json').read_text());h=lambda x:hashlib.sha256(x).hexdigest();outdir=D/'located-native';outdir.mkdir();rows={}
for src in sorted((D/'located').iterdir()):
 for name in ['VER_2','a']:
  for ed in ['candidate','previous']:
   dst=outdir/(src.name+'-'+name+'-'+ed);dst.write_bytes(b'sentinel');dst.chmod(0o640);os.utime(dst,ns=(10**9,10**9));bs=src.read_bytes()
   r=subprocess.run([D/('native'if ed=='candidate'else'previous'),'--set-rpath','$ORIGIN/a','--replace-needed','libchoice.so',name,'--output',dst,src],capture_output=True);data=dst.read_bytes()
   assert src.read_bytes()==bs
   if r.returncode:assert data==b'sentinel'and dst.stat().st_mode&0o777==0o640 and dst.stat().st_mtime_ns==10**9
   assert h(data)==expect[src.name+'-'+name+'.actual'],(src.name,name,ed,r.returncode,r.stderr,h(data))
   rows['/'.join([src.name,name,ed])]=dict(status=r.returncode,stdout=r.stdout.decode(),stderr=r.stderr.decode(),output=h(data),source=h(bs),mode=oct(dst.stat().st_mode&0o777),mtime_ns=dst.stat().st_mtime_ns)
(D/'located-native-current.json').write_text(json.dumps(rows,indent=2)+'\n');print('PASS40 native commands; all historical20 chosen and VM bytes identical')
