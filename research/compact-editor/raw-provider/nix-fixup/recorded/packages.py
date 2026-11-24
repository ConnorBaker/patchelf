from pathlib import Path
import re, shutil, subprocess as sp, json, sys
d=Path(sys.argv[1]); binary=Path(sys.argv[2]); subject=d/'working'
base=Path('/usr/lib/aarch64-linux-gnu')
needed=['libbz2.so.1.0','libc.so.6','ld-linux-aarch64.so.1']
assert re.findall(r'\(NEEDED\).*?\[([^\]]+)\]',sp.check_output(['readelf','-dW','/usr/bin/bzip2'],text=True))==needed
for sub in ['wrong','allowed/first','allowed/last','later']:
 (d/sub).mkdir(parents=True,exist_ok=True)
bad=bytearray((base/needed[0]).read_bytes()[:52]); bad[18:20]=b'\x03\x00'; (d/'wrong'/needed[0]).write_bytes(bad)
yes=[d/'allowed/first'/needed[1],d/'allowed/last'/needed[0],d/'allowed/last'/needed[2]]
for x in yes:
 if not x.exists(): x.symlink_to(base/x.name)
path=':'.join((str(d/'wrong'), 'relative', str(d/'allowed/first'), '', str(d/'allowed/last'), str(d/'later'), ''))
summary=[]
def public(*args): return sp.run([binary,*args,subject],check=True,capture_output=True).stdout.decode().strip('\n')
for prefix in ['',str(d/'allowed')]:
 shutil.copy('/usr/bin/bzip2',subject);public('--set-rpath',path)
 initial=subject.read_bytes()
 prediction=sp.check_output(['lean','--run',Path(__file__).with_name('Bzip.lean'),path,prefix,*yes],text=True).splitlines()
 trace=d/'strace'
 cmd=[binary,'--shrink-rpath',*(['--allowed-rpath-prefixes',prefix] if prefix else []),subject]
 sp.run(['strace','-f','-s','4096','-qq','-e','trace=openat','-o',trace,*cmd],check=True)
 calls=[m[1] for line in trace.read_text().splitlines() if (m:=re.search(r'openat\([^,]+, "([^"]+)"',line)) and m[1].startswith(str(d)+'/') and Path(m[1]).name in needed]
 assert calls==[p.split(' ',1)[1] for p in prediction[1:]],(calls,prediction)
 assert public('--print-rpath')==prediction[0]
 payload=b'trace-preserved package\n'*128
 coded=sp.check_output([subject,'-c'],input=payload)
 assert sp.check_output([subject,'-dc'],input=coded)==payload
 summary.append(dict(prefix=prefix,output=prediction[0],calls=prediction[1:],changed=subject.read_bytes()!=initial,compressed=len(coded),roundtrip=len(payload)))
print(json.dumps(summary).replace(str(d),'$D'))
shutil.copy('/usr/bin/bzip2',subject)
public('--set-rpath',path)
before=subject.read_bytes()
badLate=d/'allowed/last'/needed[0]
badLate.unlink(); badLate.write_bytes(b'broken')
tr=d/'late.trace'
p=sp.run(['strace','-f','-s','4096','-qq','-e','trace=openat','-o',tr,binary,'--shrink-rpath',subject],capture_output=True)
assert p.returncode==1 and b'missing ELF header' in p.stderr and subject.read_bytes()==before
calls=[m[1] for ln in tr.read_text().splitlines() if (m:=re.search(r'openat\([^,]+, "([^"]+)"',ln)) and m[1].startswith(str(d)+'/') and Path(m[1]).name in needed]
assert len(calls)==7 and calls[-1]==str(badLate)
badLate.unlink(); badLate.symlink_to(base/badLate.name)
print("short header after 6 completed provider queries: status 1, original retained")
