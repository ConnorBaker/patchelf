from pathlib import Path
from construct import construct,headers
import json,subprocess,hashlib,sys
d,source,repacked=map(Path,sys.argv[1:])
res=[]
for n in (466,467,468):
 try:
  b=construct(source,b'/'+b'q'*(n-1),29)
  f=d/('request-'+str(n));f.write_bytes(b);f.chmod(0o755)
  q=subprocess.run([f,'3612','application-owned-bytes-read-by-the-running-ELF'],capture_output=True,text=True)
  res.append(dict(length=n,result='published',fileSHA256=hashlib.sha256(b).hexdigest(),guest=[q.returncode,q.stdout,q.stderr]))
 except AssertionError as e:res.append(dict(length=n,result='declined',reason=str(e)))
# Rounded translations for the first overlapping byte if the 64-KiB cutoff were removed.
# For request 468, the new pool would contain 'q' there; the later RW page maps zero.
start=0xfd18;pool=277;idx=0x10000-start
res.append(dict(expectedIndex=idx,requestedByteAtVA10000=ord('q'),mappedByteAtVA10000=0,maximum=65536-start-pool-1))
parts=headers(repacked.read_bytes())
try:construct(repacked,b'/new',29)
except (ValueError,AssertionError) as e:res.append(dict(previouslyRepacked=str(repacked),loadCount=sum(h[0]==1 for h in parts[2]),result='outside two-LOAD source restriction',reason=str(e)))
(d/'bounds.json').write_text(json.dumps(res,indent=2)+'\n')
