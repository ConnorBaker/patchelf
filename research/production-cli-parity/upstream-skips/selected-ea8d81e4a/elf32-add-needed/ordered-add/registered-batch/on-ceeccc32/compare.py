"""Compare the normal candidate executable with the local VM and source-certified bytes."""
import hashlib,json,os,subprocess,sys,tempfile,time
from pathlib import Path
native,work=map(lambda x:Path(x).resolve(),sys.argv[1:3]); concurrent="--wait" in sys.argv[3:]
def sha(b):return hashlib.sha256(b).hexdigest()
checks={}
with tempfile.TemporaryDirectory(prefix='add-native-compare-') as td:
 t=Path(td);(t/'raw').write_bytes(bytes([255,110]))
 def command(label,src,names,reference):
  out=t/('result-'+label.replace('/','-'));out.write_bytes(b'sentinel')
  run=subprocess.run([native,*[v for n in names for v in ['--add-needed',n]],'--output',out,src],capture_output=True)
  assert run.returncode==0,(label,run.stderr)
  if concurrent:
   deadline=time.monotonic()+700
   while not(reference.is_file() and reference.stat().st_size>16):
    if time.monotonic()>deadline:raise TimeoutError(label)
    time.sleep(.2)
  expected=reference.read_bytes();assert out.read_bytes()==expected,label
  checks[label]=sha(expected)
  return out
 for f in ['ordinary','large','duplicate','client','stripped']:
  for l,ns in [('one',['libfoo.so']),('pair',['libfoo.so','libbar.so']),('reverse',['libbar.so','libfoo.so']),('repeated',['libfoo.so','libbar.so','libfoo.so']),('same',['libfoo.so','libfoo.so'])]:
   command(f+'-'+l,work/'one'/f,ns,work/'out'/(f+'-'+l))
 for f in ['ordinary','add-needed-anchor','add-needed-anchor-stripped']:
  src=work/'data'/f
  for j in range(1,9):
   label=f+'.'+str(j);src=command(label,src,[('libfoo.so' if j%2 else 'libbar.so')],work/'series'/label)
 raw='@'+str(t/'raw')
 src=work/'one'/'client'
 one=command('counted-one',src,[raw],work/'out'/'counted-one')
 command('counted-pair',src,[raw,'libfoo.so'],work/'out'/'counted-pair')
 command('counted-repeat',one,[raw],work/'out'/'counted-repeat')
print(json.dumps({'candidate':'ceeccc32e09d31d8a2d84a4bc87a138b0ee14b94','native_sha256':sha(native.read_bytes()),'outputs':checks},indent=2))
