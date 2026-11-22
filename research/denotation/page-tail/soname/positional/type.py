from pathlib import Path
import sys,subprocess,hashlib,os
w=Path(sys.argv[1]);key=sys.argv[2];tool=w/key;src=w/'ET_EXEC'
for literal in ['libsample.so','new']:
 d=w/('etype-'+key+literal);d.write_bytes(b'old destination');d.chmod(0o755)
 p=subprocess.run([tool,'set-soname','--output',d,literal,src],capture_output=True,text=True)
 print(key,literal,p.returncode,p.stderr.strip(),hashlib.sha256(d.read_bytes()).hexdigest(), [x.partition('[')[2].partition(']')[0] for x in subprocess.run(['readelf','-Wd',d],capture_output=True,text=True).stdout.splitlines() if '(SONAME)' in x],subprocess.run([d],capture_output=True).returncode if p.returncode==0 else None)
