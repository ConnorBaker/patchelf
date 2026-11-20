"""Replay GNU and SysV bucket/chain alias controls on two published binaries."""
from pathlib import Path
import argparse,hashlib,json,struct,subprocess,sys
p=argparse.ArgumentParser()
for a in ['src','sysroot','qemu','old','candidate','dlsym','out']:
 p.add_argument('--'+a,type=Path,required=True)
a=p.parse_args();a.out.mkdir(exist_ok=False);here=Path(__file__).resolve().parent
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def guest(file,name):
 if 'unversioned' in file.name:
  return [subprocess.run([a.qemu,'-L',a.sysroot,'-E','LD_LIBRARY_PATH='+str(a.src),a.dlsym,file,name],capture_output=True,timeout=7).returncode]
 return [subprocess.run([a.qemu,'-L',a.sysroot,'-E','LD_LIBRARY_PATH='+str(a.src),a.src/'driver',file,name,ver],capture_output=True,timeout=7).returncode for ver in ('V1','V2')]
def put(b,o,v):struct.pack_into('<I',b,o,v)
cases=['sysv-select','gnu-select','same-implementation','ordered-sysv','unversioned-sysv']
def file(n):return a.out/(n+'.so')
for case,script in zip(cases,['hash-collision.py','hash-gnu-collision.py']):
 subprocess.run([sys.executable,here/script,a.src/'safe2.so',file(case)],check=True)
for case,address in [('same-implementation',4096),('ordered-sysv',4102)]:
 b=bytearray(file('sysv-select').read_bytes())
 b[0x4f0:0x500]=b[0x3e0:0x3f0];put(b,0x4f4,address)
 struct.pack_into('<H',b,0x73e,14)
 for k,val in enumerate((2,41,40,31)):put(b,0x2ed4+k*4,val)
 put(b,0x2f60,14);put(b,0x2f8c,0x2ed4);file(case).write_bytes(b)
b=bytearray(file('ordered-sysv').read_bytes());put(b,0x2fc8,24);put(b,0x2fb8,24);put(b,0x2fc0,24);file('unversioned-sysv').write_bytes(b)
rows=[]
for case in cases:
 src=file(case)
 q='agmuAVEC' if case=='gnu-select' else 'answer'
 oldLookup=guest(src,q)
 for k,bin in [('old',a.old),('candidate',a.candidate)]:
  output=file(case+'-'+k);output.write_bytes(b'sentinel')
  r=subprocess.run([bin,'--replace-needed','old.so','V2','--output',output,src],capture_output=True,timeout=8)
  row=dict(case=case,editor=k,source=digest(src),source_returns=oldLookup,rc=r.returncode,
           diagnostic=r.stderr.decode().strip(),output=digest(output))
  if r.returncode:
   assert output.read_bytes()==b'sentinel' and case=='unversioned-sysv' and k=='candidate',row
  else:
   row['returns']=guest(output,q)
   row['needed']=subprocess.run([bin,'--print-needed',output],capture_output=True,check=True).stdout.decode().splitlines()
   assert row['needed']==['V2'],row
   if k=='candidate':
    assert row['returns']==oldLookup,row
    data=output.read_bytes()
    assert struct.unpack_from('<I',data,0x2f84)[0]==14
    pool=0x800 if case=='gnu-select' else 0x19c
    assert data[pool+14:pool+17]==b'V2\0'
    if case=='ordered-sysv':
     # Change just chain[40]/DT_NEEDED to the other stored V2 index.
     # The external dependency name and all symbol/version payloads stay fixed.
     adjusted=bytearray(data);put(adjusted,0x2f84,31)
     intervention=file('restore-index');intervention.write_bytes(adjusted)
     row['intervention_returns']=guest(intervention,q)
     assert row['intervention_returns']==[88,92]
   if k=='old' and case in ('sysv-select','gnu-select'):assert row['returns']==[92,92] and oldLookup==[35,92],row
   if k=='old' and case=='ordered-sysv':assert row['returns']==[88,92] and oldLookup==[35,92],row
   if k=='old' and case=='unversioned-sysv':assert row['returns']==[88] and oldLookup==[35],row
  print(case,k,row.get('returns'),row['diagnostic'],flush=True)
  rows.append(row)
(a.out/'results.json').write_text(json.dumps(dict(old=digest(a.old),candidate=digest(a.candidate),cases=rows),indent=2)+'\n')
