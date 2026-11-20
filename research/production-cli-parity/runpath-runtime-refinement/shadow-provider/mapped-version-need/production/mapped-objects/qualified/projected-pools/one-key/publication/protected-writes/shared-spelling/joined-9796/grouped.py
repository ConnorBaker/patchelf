from pathlib import Path
import subprocess,sys,hashlib,json,os
if len(sys.argv) != 6:
 raise SystemExit('usage: grouped.py BASELINE CANDIDATE I386_SOURCE MIPS_SOURCE NEW_DIRECTORY')
old,current,i386,mips,work=map(lambda x: Path(x).resolve(),sys.argv[1:])
work.mkdir()
exes=[old,current];inputs=[i386,mips]
req=[b'--replace-needed',b'libchoice.so',b'other.so']
requests=[req,[b'--print-needed']+req,[b'--print-rpath',b'--print-needed']+req,req+[b'--add-needed',b'libextra.so'],req+[b'--remove-needed',b'libextra.so'],req+[b'--remove-rpath'],req+[b'--add-needed',bytes([255])],req+[b'--remove-needed',bytes([255])],req+[b'--page-size',b'4096'],[b'--remove-rpath'],[b'--remove-needed',b'libchoice.so'],[b'--print-needed']]
sha=lambda x:hashlib.sha256(x).hexdigest()
rows=[]
for f in inputs:
 for a in requests:
  values=[]
  for x in exes:
   dst=work/'dest';dst.write_bytes(b'sentinel');p=subprocess.run([os.fsencode(x),*a,b'--output',b'dest',os.fsencode(f)],cwd=work,capture_output=True)
   values.append(dict(code=p.returncode,stdout=p.stdout.hex(),stderr=p.stderr.hex(),out=sha(dst.read_bytes()),changed=dst.read_bytes()!=b'sentinel'))
  assert values[0]==values[1],(f,a,values)
  rows.append(dict(input=str(f.name),source=sha(f.read_bytes()),argv=[x.hex() for x in a],observation=values[0]))
(work/'grouped.json').write_text(json.dumps(dict(products=[sha(x.read_bytes()) for x in exes],rows=rows),indent=2)+'\n')
print(len(rows))
