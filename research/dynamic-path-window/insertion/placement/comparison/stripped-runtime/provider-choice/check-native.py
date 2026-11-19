#!/usr/bin/env python3
"""Native provider discriminator for ONLY this generated benign stripped fixture family."""
import argparse,hashlib,json,pathlib,subprocess,struct,platform
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--fixture',required=True,type=pathlib.Path);p.add_argument('--after',type=pathlib.Path);p.add_argument('--report',required=True,type=pathlib.Path);a=p.parse_args();assert platform.machine()=='aarch64';d=a.fixture.resolve();g=json.loads((d/'generation.json').read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for name in ['no-path','with-rpath','first/libchoice.so','second/libchoice.so']:assert sha(d/name)==g['files'][name]['sha256']
cases=[(d/'no-path','choice=22\n'),(d/'with-rpath','choice=11\n')]
if a.after:
 b=bytearray((d/'with-rpath').read_bytes());ph=struct.unpack_from('<Q',b,32)[0];stride,count=struct.unpack_from('<HH',b,54)
 dynamics=[struct.unpack_from('<IIQQQQQQ',b,ph+i*stride)for i in range(count)if struct.unpack_from('<I',b,ph+i*stride)[0]==2];assert len(dynamics)==1
 dyn=dynamics[0];rows=[]
 for off in range(dyn[2],dyn[2]+dyn[5],16):
  tag=struct.unpack_from('<Q',b,off)[0]
  if tag==0:break
  rows.append((off,tag))
 assert rows[-1][1]==15 and sum(tag in(15,29)for _,tag in rows)==1
 off=rows[-1][0];b[off:off+8]=bytes(8)
 assert a.after.resolve().read_bytes()==b,'After must be exactly the known benign app with only trailing RPATH tag zeroed'
 cases.append((a.after.resolve(),'choice=22\n'))
r={'LD_LIBRARY_PATH':str(d/'second'),'cases':[],'limits':'Only these intentionally benign generated app/providers executed; finite native resolution control, not whole loader or arbitrary application equivalence.'}
for f,expected in cases:
 h=sha(f);o=subprocess.run([str(f)],env={'PATH':'/usr/bin:/bin','LANG':'C','LC_ALL':'C','LD_LIBRARY_PATH':str(d/'second')},capture_output=True,text=True,timeout=10)
 r['cases'].append({'file':str(f),'sha256':h,'expected_stdout':expected,'exit':o.returncode,'stdout':o.stdout,'stderr':o.stderr,'match':o.returncode==0 and o.stdout==expected and not o.stderr});assert sha(f)==h
with a.report.open('x')as out:json.dump(r,out,indent=2);out.write('\n')
assert all(c['match']for c in r['cases']),r
print(a.report)
