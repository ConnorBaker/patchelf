"""Ordinary loader flags/path composition; independent two-root DYNAMIC readings."""
import argparse,hashlib,json,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for key in ('arm','s390x','candidate','prior','upstream','work'):
 p.add_argument('--'+key,required=True,type=Path)
a=p.parse_args();a.work.mkdir()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
from observations import read
records=[]
for arch in ('arm','s390x'):
 src=getattr(a,arch);before=read(src.read_bytes());source_hash=sha(src)
 for label,args in [('flag-first',['--no-default-lib','--set-rpath','/opt/package/lib']),('path-first',['--set-rpath','/opt/package/lib','--no-default-lib'])]:
  outcomes={}
  for tool in ('prior','candidate','upstream'):
   dst=a.work/(arch+'-'+label+'-'+tool+'.so');dst.write_bytes(b'SENTINEL')
   proc=subprocess.run([getattr(a,tool),*args,'--output',dst,src],capture_output=True)
   row={'status':proc.returncode,'stderr_hex':proc.stderr.hex(),'output_sha256':sha(dst)}
   if tool=='prior':assert proc.returncode!=0 and dst.read_bytes()==b'SENTINEL'
   else:
    assert proc.returncode==0,(arch,label,tool,proc.stderr)
    after=read(dst.read_bytes());row['observations']=after
    for role in before:
     row.setdefault('requested_flags',{})[role]=after[role]['flags1']==before[role]['flags1']|0x800
     if tool=='candidate' or arch=='arm':assert row['requested_flags'][role]
     assert [x for x in after[role]['strings'] if x[0] not in (15,29)]==[x for x in before[role]['strings'] if x[0] not in (15,29)]
     assert [x for x in after[role]['strings'] if x[0] in (15,29)]==[[29,b'/opt/package/lib'.hex()]]
     assert after[role]['other_rows']==before[role]['other_rows']
     assert after[role]['gnu_hash']==before[role]['gnu_hash']
   outcomes[tool]=row
  assert sha(src)==source_hash
  records.append({'arch':arch,'args':args,'source_sha256':source_hash,'tools':outcomes})
(a.work/'results.json').write_text(json.dumps({'tools':{k:sha(getattr(a,k)) for k in ('prior','candidate','upstream')},'cases':records},indent=2)+'\n')
print(json.dumps({'paired_successes':8,'historical_refusals':4}))
